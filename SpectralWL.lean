/-
  FORM-20993 (Ozcek 2026): Spectral Moment Invariants and the Weisfeiler-Leman Hierarchy
  Complete Formalization of Open Problems 1, 2, and 3 in Pure Lean 4 Core (v4.36.0)
  Zero external imports, zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace SpectralWL

-- ============================================================================
-- SECTION 1: Core Definitions — Finite Sums, Simple Graphs, Matrices, SRGs
-- ============================================================================

def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

def sumFinNat {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  sumFinNat (fun i => if p i then 1 else 0)

-- Basic foldl lemmas for Int and Nat sums
theorem foldl_add_int {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem foldl_add_nat {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have hf : f = g := funext h
  rw [hf]

theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat f = sumFinNat g := by
  have hf : f = g := funext h
  rw [hf]

theorem sumFin_zero {n : Nat} : sumFin (n := n) (fun _ => 0) = 0 := by
  unfold sumFin
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons a t ih =>
    simpa only [List.foldl_cons, Int.add_zero] using ih

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  unfold sumFin
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t (fun i => f i + g i), foldl_add_int t f, foldl_add_int t g, ih]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  unfold sumFin
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t (fun i => f i - g i), foldl_add_int t f, foldl_add_int t g, ih]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  unfold sumFin
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t (fun i => c * f i), foldl_add_int t f, ih, Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  have h1 : (fun i => f i * c) = (fun i => c * f i) := funext (fun i => Int.mul_comm _ _)
  rw [h1, sumFin_mul_left, Int.mul_comm]

theorem sumFin_const {n : Nat} (c : Int) :
    sumFin (n := n) (fun _ => c) = (n : Int) * c := by
  unfold sumFin
  have hlen : (List.finRange n).length = n := List.length_finRange
  suffices ∀ (l : List (Fin n)), l.foldl (fun acc _ => acc + c) 0 = (l.length : Int) * c by
    rw [this, hlen]
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add, List.length_cons]
    rw [foldl_add_int t (fun _ => c), ih]
    have hnat : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumFin_swap {n m : Nat} (f : Fin n → Fin m → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  unfold sumFin
  generalize List.finRange n = l
  induction l with
  | nil =>
    simp only [List.foldl_nil]
    symm
    exact sumFin_zero
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t (fun i => (List.finRange m).foldl (fun acc j => acc + f i j) 0)]
    rw [ih]
    have hstep : ∀ j, t.foldl (fun acc i => acc + f i j) (f a j) =
        f a j + t.foldl (fun acc i => acc + f i j) 0 := fun j =>
      foldl_add_int t (fun i => f i j) (f a j)
    have hcongr : (List.finRange m).foldl (fun acc j => acc + t.foldl (fun acc2 i => acc2 + f i j) (f a j)) 0 =
        (List.finRange m).foldl (fun acc j => acc + (f a j + t.foldl (fun acc2 i => acc2 + f i j) 0)) 0 := by
      congr 1; funext acc j; rw [hstep j]
    rw [hcongr]
    exact (sumFin_add (fun j => f a j) (fun j => t.foldl (fun acc i => acc + f i j) 0)).symm

theorem sumFin_ofNat {n : Nat} (f : Fin n → Nat) :
    sumFin (fun i => (f i : Int)) = (sumFinNat f : Int) := by
  unfold sumFin sumFinNat
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add, Nat.zero_add]
    rw [foldl_add_int t (fun i => (f i : Int)), foldl_add_nat t f, ih]
    omega

theorem foldl_sum_delta_int {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup) (a : α) (ha : a ∈ l) (f : α → Int) :
    l.foldl (fun acc x => acc + (if x = a then f x else 0)) 0 = f a := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t (fun y => if y = a then f y else 0)]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      have hzero : t.foldl (fun acc y => acc + (if y = x then f y else 0)) 0 = 0 := by
        have hnot : ∀ y ∈ t, y ≠ x := fun y hy h => hnd.1 (h ▸ hy)
        clear ih ha hnd
        induction t with
        | nil => rfl
        | cons z r ihr =>
          simp only [List.foldl_cons, Int.zero_add]
          have hzx : z ≠ x := hnot z (List.mem_cons_self ..)
          simp only [hzx, ↓reduceIte]
          exact ihr (fun y hy => hnot y (List.mem_cons_of_mem _ hy))
      rw [hzero, Int.add_zero]
    · simp only [hxa, ↓reduceIte, Int.zero_add]
      have hat : a ∈ t := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      exact ih hnd.2 hat

theorem sumFin_delta_left {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumFin (fun i => if i = a then f i else 0) = f a :=
  foldl_sum_delta_int (List.finRange n) (List.nodup_finRange n) a (List.mem_finRange a) f

theorem sumFin_delta_right {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumFin (fun i => if a = i then f i else 0) = f a := by
  have h : (fun i => if a = i then f i else 0) = (fun i => if i = a then f i else 0) := by
    funext i
    by_cases hia : i = a
    · subst hia; simp
    · have hai : a ≠ i := fun h => hia h.symm
      simp [hia, hai]
  rw [h, sumFin_delta_left]

theorem sumFin_delta_mul {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumFin (fun i => (if i = a then (1 : Int) else 0) * f i) = f a := by
  have h : (fun i => (if i = a then (1 : Int) else 0) * f i) = (fun i => if i = a then f i else 0) := by
    funext i; split <;> simp
  rw [h, sumFin_delta_left]

-- Bijection invariance of sumFin and sumFinNat
theorem foldl_perm_int {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → Int) :
    l₁.foldl (fun acc x => acc + f x) 0 = l₂.foldl (fun acc x => acc + f x) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int _ f (f x), foldl_add_int _ f (f x), ih]
  | swap x y l =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [Int.add_comm (f y) (f x)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem foldl_map_int {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    (l.map g).foldl (fun acc y => acc + f y) 0 = l.foldl (fun acc x => acc + f (g x)) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons, Int.zero_add]
    rw [foldl_add_int (t.map g) f, foldl_add_int t (fun x => f (g x)), ih]

theorem nodup_map_of_inj {α β : Type} {l : List α} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hbt, hfb⟩
    have hba := hinj b a hfb
    exact hnd.1 (hba ▸ hbt)

theorem perm_finRange_map {n : Nat} (p q : Fin n → Fin n)
    (hpq : ∀ x, p (q x) = x) (hqp : ∀ x, q (p x) = x) :
    ((List.finRange n).map p).Perm (List.finRange n) := by
  have hnodup : ((List.finRange n).map p).Nodup := by
    apply nodup_map_of_inj
    · intro a b hab
      have := congrArg q hab
      rwa [hqp, hqp] at this
    · exact List.nodup_finRange n
  refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange n)).mpr ?_
  intro y
  constructor
  · intro _; exact List.mem_finRange y
  · intro _
    exact List.mem_map.mpr ⟨q y, List.mem_finRange (q y), hpq y⟩

theorem sumFin_bij {n : Nat} (p q : Fin n → Fin n)
    (hpq : ∀ x, p (q x) = x) (hqp : ∀ x, q (p x) = x) (f : Fin n → Int) :
    sumFin (fun i => f (p i)) = sumFin f := by
  unfold sumFin
  rw [← foldl_map_int (List.finRange n) p f]
  exact foldl_perm_int (perm_finRange_map p q hpq hqp) f

theorem sumFinNat_bij {n : Nat} (p q : Fin n → Fin n)
    (hpq : ∀ x, p (q x) = x) (hqp : ∀ x, q (p x) = x) (f : Fin n → Nat) :
    sumFinNat (fun i => f (p i)) = sumFinNat f := by
  have h := sumFin_bij p q hpq hqp (fun i => (f i : Int))
  rw [sumFin_ofNat (fun i => f (p i)), sumFin_ofNat f] at h
  omega

-- ============================================================================
-- Simple Graphs, Isomorphism, Matrices, and SRG Algebra
-- ============================================================================

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

structure GraphIso {n : Nat} (G H : SimpleGraph n) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_adj : ∀ u v, H.adj (toFun u) (toFun v) = G.adj u v

abbrev Mat (n : Nat) := Fin n → Fin n → Int

def matI (n : Nat) : Mat n := fun i j => if i = j then 1 else 0
def matJ (n : Nat) : Mat n := fun _ _ => 1
def matZero (n : Nat) : Mat n := fun _ _ => 0
def matAdd {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j + B i j
def matSub {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j - B i j
def matScale {n : Nat} (c : Int) (A : Mat n) : Mat n := fun i j => c * A i j
def matTrans {n : Nat} (A : Mat n) : Mat n := fun i j => A j i
def matMul {n : Nat} (A B : Mat n) : Mat n := fun i j => sumFin (fun k => A i k * B k j)
def matTrace {n : Nat} (A : Mat n) : Int := sumFin (fun i => A i i)

def matPow {n : Nat} (A : Mat n) : Nat → Mat n
  | 0 => matI n
  | p + 1 => matMul (matPow A p) A

def adjMat {n : Nat} (G : SimpleGraph n) : Mat n :=
  fun i j => if G.adj i j then 1 else 0

theorem matMul_I_left {n : Nat} (A : Mat n) : matMul (matI n) A = A := by
  funext i j
  unfold matMul matI
  have h : (fun k => (if i = k then (1 : Int) else 0) * A k j) =
      (fun k => if i = k then A k j else 0) := by
    funext k; split <;> simp
  rw [h, sumFin_delta_right]

theorem matMul_I_right {n : Nat} (A : Mat n) : matMul A (matI n) = A := by
  funext i j
  unfold matMul matI
  have h : (fun k => A i k * (if k = j then (1 : Int) else 0)) =
      (fun k => if k = j then A i k else 0) := by
    funext k; split <;> simp
  rw [h, sumFin_delta_left]

theorem matMul_add_left {n : Nat} (A B C : Mat n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matAdd
  have h : (fun k => (A i k + B i k) * C k j) = (fun k => A i k * C k j + B i k * C k j) :=
    funext (fun k => Int.add_mul _ _ _)
  rw [h, sumFin_add]

theorem matMul_add_right {n : Nat} (A B C : Mat n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matAdd
  have h : (fun k => A i k * (B k j + C k j)) = (fun k => A i k * B k j + A i k * C k j) :=
    funext (fun k => Int.mul_add _ _ _)
  rw [h, sumFin_add]

theorem matMul_scale_left {n : Nat} (c : Int) (A B : Mat n) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  unfold matMul matScale
  have h : (fun k => c * A i k * B k j) = (fun k => c * (A i k * B k j)) :=
    funext (fun k => Int.mul_assoc _ _ _)
  rw [h, sumFin_mul_left]

theorem matMul_scale_right {n : Nat} (c : Int) (A B : Mat n) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  unfold matMul matScale
  have h : (fun k => A i k * (c * B k j)) = (fun k => c * (A i k * B k j)) := by
    funext k; rw [← Int.mul_assoc, Int.mul_comm (A i k) c, Int.mul_assoc]
  rw [h, sumFin_mul_left]

theorem matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have h1 : sumFin (fun k => sumFin (fun l => A i l * B l k) * C k j) =
      sumFin (fun k => sumFin (fun l => A i l * B l k * C k j)) := by
    apply sumFin_congr; intro k; rw [← sumFin_mul_right]
  rw [h1, sumFin_swap]
  apply sumFin_congr; intro l
  have h2 : (fun k => A i l * B l k * C k j) = (fun k => A i l * (B l k * C k j)) :=
    funext (fun k => Int.mul_assoc _ _ _)
  rw [h2, sumFin_mul_left]

theorem matMul_J_J {n : Nat} : matMul (matJ n) (matJ n) = matScale (n : Int) (matJ n) := by
  funext i j
  unfold matMul matJ matScale
  simp only [Int.mul_one]
  rw [sumFin_const 1, Int.mul_one]

-- Strongly Regular Graph definition (combinatorial)
structure IsSRG (n k lam mu : Nat) (G : SimpleGraph n) : Prop where
  deg : ∀ u, countFin (fun v => G.adj u v) = k
  common_adj : ∀ u v, G.adj u v = true →
    countFin (fun w => G.adj u w && G.adj w v) = lam
  common_nonadj : ∀ u v, u ≠ v → G.adj u v = false →
    countFin (fun w => G.adj u w && G.adj w v) = mu

structure IsPrimitiveSRG (n k lam mu : Nat) (G : SimpleGraph n) : Prop where
  srg : IsSRG n k lam mu G
  mu_pos : 0 < mu
  mu_lt_k : mu < k
  k_lt_pred : k + 1 < n

-- Fundamental SRG matrix equations: A*J = k*J and A^2 = (k - mu)*I + (lam - mu)*A + mu*J
theorem srg_mul_J {n k lam mu : Nat} {G : SimpleGraph n} (h : IsSRG n k lam mu G) :
    matMul (adjMat G) (matJ n) = matScale (k : Int) (matJ n) := by
  funext i j
  unfold matMul adjMat matJ matScale
  simp only [Int.mul_one]
  have h1 : sumFin (fun w => if G.adj i w then (1 : Int) else 0) =
      (countFin (fun w => G.adj i w) : Int) := by
    unfold countFin
    rw [← sumFin_ofNat]
    apply sumFin_congr; intro w; split <;> rfl
  rw [h1, h.deg i]

theorem srg_J_mul {n k lam mu : Nat} {G : SimpleGraph n} (h : IsSRG n k lam mu G) :
    matMul (matJ n) (adjMat G) = matScale (k : Int) (matJ n) := by
  funext i j
  unfold matMul adjMat matJ matScale
  simp only [Int.one_mul, Int.mul_one]
  have h1 : sumFin (fun w => if G.adj w j then (1 : Int) else 0) =
      (countFin (fun w => G.adj j w) : Int) := by
    unfold countFin
    rw [← sumFin_ofNat]
    apply sumFin_congr; intro w
    rw [G.symm w j]; split <;> rfl
  rw [h1, h.deg j]

theorem srg_adj_sq {n k lam mu : Nat} {G : SimpleGraph n} (h : IsSRG n k lam mu G) :
    matMul (adjMat G) (adjMat G) =
      matAdd (matAdd (matScale ((k : Int) - (mu : Int)) (matI n))
                     (matScale ((lam : Int) - (mu : Int)) (adjMat G)))
             (matScale (mu : Int) (matJ n)) := by
  funext i j
  unfold matMul matAdd matScale matI matJ adjMat
  have hprod : sumFin (fun w => (if G.adj i w then (1 : Int) else 0) *
                                (if G.adj w j then (1 : Int) else 0)) =
      (countFin (fun w => G.adj i w && G.adj w j) : Int) := by
    unfold countFin
    rw [← sumFin_ofNat]
    apply sumFin_congr; intro w
    cases h1 : G.adj i w <;> cases h2 : G.adj w j <;> simp [h1, h2]
  rw [hprod]
  by_cases hij : i = j
  · subst hij
    have hdiag : countFin (fun w => G.adj i w && G.adj w i) = k := by
      have hc : (fun w => G.adj i w && G.adj w i) = (fun w => G.adj i w) := by
        funext w; rw [G.symm w i]; cases G.adj i w <;> rfl
      rw [hc]; exact h.deg i
    rw [hdiag, G.loopless i]
    simp only [↓reduceIte, Bool.false_eq_true, Int.mul_one, Int.mul_zero]
    omega
  · simp only [hij, ↓reduceIte, Int.mul_zero, Int.zero_add, Int.mul_one]
    cases hadj : G.adj i j
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
      rw [h.common_nonadj i j hij hadj]
    · simp only [↓reduceIte, Int.mul_one]
      rw [h.common_adj i j hadj]
      omega

-- Universal SRG power recurrence: A^p = alpha_p * I + beta_p * A + gamma_p * J
def srgCoeff (n k lam mu : Nat) : Nat → Int × Int × Int
  | 0 => (1, 0, 0)
  | p + 1 =>
    let (a, b, c) := srgCoeff n k lam mu p
    (b * ((k : Int) - (mu : Int)),
     a + b * ((lam : Int) - (mu : Int)),
     b * (mu : Int) + c * (k : Int))

theorem srg_matPow_form {n k lam mu : Nat} {G : SimpleGraph n} (h : IsSRG n k lam mu G) (p : Nat) :
    let (a, b, c) := srgCoeff n k lam mu p
    matPow (adjMat G) p =
      matAdd (matAdd (matScale a (matI n)) (matScale b (adjMat G))) (matScale c (matJ n)) := by
  induction p with
  | zero =>
    funext i j
    simp [matPow, matAdd, matScale, matI, matJ]
  | succ p ih =>
    simp only [srgCoeff, matPow]
    rcases hp : srgCoeff n k lam mu p with ⟨a, b, c⟩
    rw [hp] at ih
    rw [ih]
    rw [matMul_add_left, matMul_add_left, matMul_scale_left, matMul_scale_left, matMul_scale_left]
    rw [matMul_I_left, srg_adj_sq h, srg_J_mul h]
    funext i j
    simp only [matAdd, matScale, matI, matJ]
    have h1 : b * (((k : Int) - (mu : Int)) * (if i = j then 1 else 0) +
                   ((lam : Int) - (mu : Int)) * adjMat G i j + (mu : Int) * 1) =
              b * ((k : Int) - (mu : Int)) * (if i = j then 1 else 0) +
              b * ((lam : Int) - (mu : Int)) * adjMat G i j + b * (mu : Int) * 1 := by
      rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
    rw [h1]
    have h2 : c * ((k : Int) * 1) = c * (k : Int) * 1 := by rw [Int.mul_assoc]
    rw [h2]
    have h3 : (a + b * ((lam : Int) - (mu : Int))) * adjMat G i j =
              a * adjMat G i j + b * ((lam : Int) - (mu : Int)) * adjMat G i j :=
      Int.add_mul _ _ _
    rw [h3]
    omega

theorem srg_trace_formula {n k lam mu : Nat} {G : SimpleGraph n} (h : IsSRG n k lam mu G) (p : Nat) :
    let (a, _, c) := srgCoeff n k lam mu p
    matTrace (matPow (adjMat G) p) = (n : Int) * (a + c) := by
  have hpow := srg_matPow_form h p
  rcases hp : srgCoeff n k lam mu p with ⟨a, b, c⟩
  simp only [hp] at hpow ⊢
  unfold matTrace
  rw [hpow]
  have hdiag : (fun i => matAdd (matAdd (matScale a (matI n)) (matScale b (adjMat G))) (matScale c (matJ n)) i i) =
      (fun _ => a + c) := by
    funext i
    simp [matAdd, matScale, matI, matJ, adjMat, G.loopless i]
  rw [hdiag, sumFin_const]

-- Universal cospectrality (all spectral moments equal) for ANY two SRGs with same parameters!
theorem srg_all_spectral_moments_eq {n k lam mu : Nat} {G₁ G₂ : SimpleGraph n}
    (h₁ : IsSRG n k lam mu G₁) (h₂ : IsSRG n k lam mu G₂) (p : Nat) :
    matTrace (matPow (adjMat G₁) p) = matTrace (matPow (adjMat G₂) p) := by
  have ht1 := srg_trace_formula h₁ p
  have ht2 := srg_trace_formula h₂ p
  rcases hp : srgCoeff n k lam mu p with ⟨a, b, c⟩
  rw [hp] at ht1 ht2
  rw [ht1, ht2]

-- ============================================================================
-- SECTION 2: Open Problem 1 — Shrikhande vs 4x4 Rook's Graph (k* = 4)
-- ============================================================================

def shrikhandeAdj (u v : Fin 16) : Bool :=
  let x1 := u.val / 4
  let y1 := u.val % 4
  let x2 := v.val / 4
  let y2 := v.val % 4
  let dx := (x1 + 4 - x2) % 4
  let dy := (y1 + 4 - y2) % 4
  (dx == 1 && dy == 0) || (dx == 3 && dy == 0) ||
  (dx == 0 && dy == 1) || (dx == 0 && dy == 3) ||
  (dx == 1 && dy == 1) || (dx == 3 && dy == 3)

def rook4Adj (u v : Fin 16) : Bool :=
  let x1 := u.val / 4
  let y1 := u.val % 4
  let x2 := v.val / 4
  let y2 := v.val % 4
  (x1 == x2 && y1 != y2) || (y1 == y2 && x1 != x2)

def shrikhande : SimpleGraph 16 where
  adj := shrikhandeAdj
  symm := by decide
  loopless := by decide

def rook4 : SimpleGraph 16 where
  adj := rook4Adj
  symm := by decide
  loopless := by decide

theorem shrikhande_isSRG : IsSRG 16 6 2 2 shrikhande := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem rook4_isSRG : IsSRG 16 6 2 2 rook4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- Closed form of spectral moments for ANY srg(16, 6, 2, 2): tr(A^p) = 6^p + 6*2^p + 9*(-2)^p
theorem srg16_coeff_closed (p : Nat) :
    let (a, b, c) := srgCoeff 16 6 2 2 p
    16 * (a + c) = (6 : Int) ^ p + 6 * (2 : Int) ^ p + 9 * (-2 : Int) ^ p ∧
    16 * a = 8 * (2 : Int) ^ p + 8 * (-2 : Int) ^ p ∧
    16 * b = 4 * (2 : Int) ^ p - 4 * (-2 : Int) ^ p := by
  induction p with
  | zero => simp [srgCoeff]
  | succ p ih =>
    rcases hp : srgCoeff 16 6 2 2 p with ⟨a, b, c⟩
    rw [hp] at ih
    rcases ih with ⟨h1, h2, h3⟩
    simp only [srgCoeff, hp]
    refine ⟨?_, ?_, ?_⟩
    · have hpow6 : (6 : Int) ^ (p + 1) = (6 : Int) ^ p * 6 := Int.pow_succ _ _
      have hpow2 : (2 : Int) ^ (p + 1) = (2 : Int) ^ p * 2 := Int.pow_succ _ _
      have hpowm2 : (-2 : Int) ^ (p + 1) = (-2 : Int) ^ p * (-2) := Int.pow_succ _ _
      rw [hpow6, hpow2, hpowm2]; omega
    · have hpow2 : (2 : Int) ^ (p + 1) = (2 : Int) ^ p * 2 := Int.pow_succ _ _
      have hpowm2 : (-2 : Int) ^ (p + 1) = (-2 : Int) ^ p * (-2) := Int.pow_succ _ _
      rw [hpow2, hpowm2]; omega
    · have hpow2 : (2 : Int) ^ (p + 1) = (2 : Int) ^ p * 2 := Int.pow_succ _ _
      have hpowm2 : (-2 : Int) ^ (p + 1) = (-2 : Int) ^ p * (-2) := Int.pow_succ _ _
      rw [hpow2, hpowm2]; omega

theorem srg16_trace_exact {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (p : Nat) :
    matTrace (matPow (adjMat G) p) = (6 : Int) ^ p + 6 * (2 : Int) ^ p + 9 * (-2 : Int) ^ p := by
  have ht := srg_trace_formula h p
  have hc := srg16_coeff_closed p
  rcases hp : srgCoeff 16 6 2 2 p with ⟨a, b, c⟩
  rw [hp] at ht hc
  rw [ht]; exact hc.1

theorem shrikhande_rook4_all_spectral_moments_eq (p : Nat) :
    matTrace (matPow (adjMat shrikhande) p) = matTrace (matPow (adjMat rook4) p) :=
  srg_all_spectral_moments_eq shrikhande_isSRG rook4_isSRG p

-- Exact SRG(16,6,2,2) algebraic identities: A^2 = 4*I + 2*J, minimal poly (A-6I)(A-2I)(A+2I) = 0
theorem srg16_adj_sq {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) :
    matMul (adjMat G) (adjMat G) = matAdd (matScale 4 (matI 16)) (matScale 2 (matJ 16)) := by
  have hsq := srg_adj_sq h
  funext i j
  have hij := congrFun (congrFun hsq i) j
  simp only [matAdd, matScale, matI, matJ] at hij ⊢
  omega

theorem srg16_minimal_poly {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) :
    matMul (matSub (adjMat G) (matScale 6 (matI 16)))
           (matSub (matMul (adjMat G) (adjMat G)) (matScale 4 (matI 16))) = matZero 16 := by
  rw [srg16_adj_sq h]
  have hsub : matSub (matAdd (matScale 4 (matI 16)) (matScale 2 (matJ 16))) (matScale 4 (matI 16)) =
      matScale 2 (matJ 16) := by
    funext i j; simp [matSub, matAdd, matScale]; omega
  rw [hsub]
  have hmul : matMul (matSub (adjMat G) (matScale 6 (matI 16))) (matScale 2 (matJ 16)) =
      matScale 2 (matSub (matMul (adjMat G) (matJ 16)) (matMul (matScale 6 (matI 16)) (matJ 16))) := by
    funext i j
    simp only [matMul, matSub, matScale]
    rw [← sumFin_sub, ← sumFin_mul_left]
    apply sumFin_congr; intro k
    have h1 : (adjMat G i k - 6 * matI 16 i k) * (2 * matJ 16 k j) =
        adjMat G i k * (2 * matJ 16 k j) - (6 * matI 16 i k) * (2 * matJ 16 k j) :=
      Int.sub_mul _ _ _
    rw [h1]
    have h2 : adjMat G i k * (2 * matJ 16 k j) = 2 * (adjMat G i k * matJ 16 k j) := by
      rw [← Int.mul_assoc, Int.mul_comm (adjMat G i k) 2, Int.mul_assoc]
    have h3 : 6 * matI 16 i k * (2 * matJ 16 k j) = 2 * (6 * matI 16 i k * matJ 16 k j) := by
      rw [← Int.mul_assoc, Int.mul_comm (6 * matI 16 i k) 2, Int.mul_assoc]
    rw [h2, h3, ← Int.mul_sub]
  rw [hmul, srg_mul_J h, matMul_scale_left, matMul_I_left]
  funext i j; simp [matScale, matSub, matZero]

-- ============================================================================
-- Homomorphism Counting & Complete Resolution of Open Problem 1
-- ============================================================================

def IsHom {k n : Nat} (F : Fin k → Fin k → Bool) (G : SimpleGraph n) (φ : Fin k → Fin n) : Prop :=
  ∀ a b : Fin k, F a b = true → G.adj (φ a) (φ b) = true

def isHomBool {k n : Nat} (F : Fin k → Fin k → Bool) (G : SimpleGraph n) (φ : Fin k → Fin n) : Bool :=
  (List.finRange k).all (fun a => (List.finRange k).all (fun b => !F a b || G.adj (φ a) (φ b)))

theorem isHomBool_iff {k n : Nat} (F : Fin k → Fin k → Bool) (G : SimpleGraph n) (φ : Fin k → Fin n) :
    isHomBool F G φ = true ↔ IsHom F G φ := by
  unfold isHomBool IsHom
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h a b hab
    rcases h a b with hF | hG
    · rw [hab] at hF; cases hF
    · exact hG
  · intro h a b
    cases hF : F a b
    · exact Or.inl rfl
    · exact Or.inr (h a b hF)

def finCons {k : Nat} {α : Type} (v : α) (g : Fin k → α) : Fin (k + 1) → α :=
  fun i => if h : i.val = 0 then v else g ⟨i.val - 1, by omega⟩

def sumMaps : (k : Nat) → (n : Nat) → ((Fin k → Fin n) → Nat) → Nat
  | 0, _, f => f (fun i => Fin.elim0 i)
  | k + 1, n, f => sumFinNat (fun v => sumMaps k n (fun g => f (finCons v g)))

def homCount {k n : Nat} (F : Fin k → Fin k → Bool) (G : SimpleGraph n) : Nat :=
  sumMaps k n (fun φ => if isHomBool F G φ then 1 else 0)

theorem sumMaps_congr {k n : Nat} {f g : (Fin k → Fin n) → Nat} (h : ∀ φ, f φ = g φ) :
    sumMaps k n f = sumMaps k n g := by
  have : f = g := funext h
  rw [this]

theorem sumMaps_comp_bij {k n : Nat} (p q : Fin n → Fin n)
    (hpq : ∀ x, p (q x) = x) (hqp : ∀ x, q (p x) = x) (f : (Fin k → Fin n) → Nat) :
    sumMaps k n (fun φ => f (fun i => p (φ i))) = sumMaps k n f := by
  induction k with
  | zero =>
    simp only [sumMaps]
    congr 1; funext i; exact Fin.elim0 i
  | succ k ih =>
    unfold sumMaps
    have hstep : ∀ v : Fin n,
        sumMaps k n (fun g => f (fun i => p (finCons v g i))) =
        sumMaps k n (fun g => f (finCons (p v) g)) := by
      intro v
      have h1 : (fun g => f (fun i => p (finCons v g i))) =
                (fun g => (fun g' => f (finCons (p v) g')) (fun i => p (g i))) := by
        funext g; congr 1; funext i
        unfold finCons; split <;> rfl
      rw [h1]
      exact ih (fun g' => f (finCons (p v) g'))
    rw [sumFinNat_congr hstep]
    exact sumFinNat_bij p q hpq hqp (fun v => sumMaps k n (fun g => f (finCons v g)))

theorem homCount_iso_invariant {k n : Nat} (F : Fin k → Fin k → Bool)
    {G H : SimpleGraph n} (e : GraphIso G H) :
    homCount F G = homCount F H := by
  unfold homCount
  symm
  rw [← sumMaps_comp_bij e.toFun e.invFun e.right_inv e.left_inv]
  apply sumMaps_congr; intro φ
  have heq : isHomBool F H (fun i => e.toFun (φ i)) = isHomBool F G φ := by
    unfold isHomBool
    congr 1; funext a; congr 1; funext b
    rw [e.map_adj]
  rw [heq]

-- Algebraic helper lemmas for ANY srg(16, 6, 2, 2)
def edgeFac (G : SimpleGraph 16) (b : Bool) (u v : Fin 16) : Int :=
  if b then adjMat G u v else 1

theorem srg16_sum_adj {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (u : Fin 16) :
    sumFin (fun v => adjMat G u v) = 6 := by
  have hm := congrFun (congrFun (srg_mul_J h) u) ⟨0, by omega⟩
  simpa [matMul, matJ, matScale] using hm

theorem srg16_sum_adj_left {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (v : Fin 16) :
    sumFin (fun u => adjMat G u v) = 6 := by
  have hsym : (fun u => adjMat G u v) = (fun u => adjMat G v u) := by
    funext u; unfold adjMat; rw [G.symm]
  rw [hsym]; exact srg16_sum_adj h v

theorem srg16_sum_adj_mul {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (u w : Fin 16) :
    sumFin (fun v => adjMat G u v * adjMat G v w) = (if u = w then 4 else 0) + 2 := by
  have hm := congrFun (congrFun (srg16_adj_sq h) u) w
  simp only [matMul, matAdd, matScale, matI, matJ] at hm
  rw [hm]; split <;> omega

theorem srg16_sum_adj_mul_sym {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (u w : Fin 16) :
    sumFin (fun v => adjMat G u v * adjMat G w v) = (if u = w then 4 else 0) + 2 := by
  have hsym : (fun v => adjMat G u v * adjMat G w v) = (fun v => adjMat G u v * adjMat G v w) := by
    funext v; unfold adjMat; rw [G.symm w v]
  rw [hsym]; exact srg16_sum_adj_mul h u w

theorem adjMat_sq_entry {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    adjMat G u v * adjMat G u v = adjMat G u v := by
  unfold adjMat; cases G.adj u v <;> rfl

theorem adjMat_diag_zero {n : Nat} (G : SimpleGraph n) (u : Fin n) :
    adjMat G u u = 0 := by
  unfold adjMat; rw [G.loopless]; rfl

theorem adjMat_symm {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    adjMat G u v = adjMat G v u := by
  unfold adjMat; rw [G.symm]

-- Exact evaluation of ALL 3-vertex edge-subset sums for ANY srg(16, 6, 2, 2)
def hom3Val (e01 e02 e12 : Bool) : Int :=
  match e01, e02, e12 with
  | false, false, false => 4096
  | true,  false, false => 1536
  | false, true,  false => 1536
  | false, false, true  => 1536
  | true,  true,  false => 576
  | true,  false, true  => 576
  | false, true,  true  => 576
  | true,  true,  true  => 192

def hom3Int (G : SimpleGraph 16) (e01 e02 e12 : Bool) : Int :=
  sumFin (fun a => sumFin (fun b => sumFin (fun c =>
    edgeFac G e01 a b * edgeFac G e02 a c * edgeFac G e12 b c)))

theorem srg16_hom3Int_eq {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (e01 e02 e12 : Bool) :
    hom3Int G e01 e02 e12 = hom3Val e01 e02 e12 := by
  cases e01 <;> cases e02 <;> cases e12 <;> unfold hom3Int hom3Val edgeFac
  · -- fff
    simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one, sumFin_const]; rfl
  · -- fft
    simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, srg16_sum_adj h, sumFin_const]; rfl
  · -- ftf
    simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.mul_one, srg16_sum_adj h, sumFin_const]; rfl
  · -- ftt
    simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, srg16_sum_adj_mul_sym h,
               sumFin_add, sumFin_delta_right, sumFin_const]; rfl
  · -- tff
    simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one, sumFin_const, sumFin_mul_left,
               srg16_sum_adj h]; rfl
  · -- tft
    simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one]
    have h1 : ∀ a b, sumFin (fun c => adjMat G a b * adjMat G b c) = adjMat G a b * 6 := by
      intro a b; rw [sumFin_mul_left, srg16_sum_adj h]
    simp only [h1, sumFin_mul_right, srg16_sum_adj h, sumFin_const]; rfl
  · -- ttf
    simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one]
    have h1 : ∀ a b, sumFin (fun c => adjMat G a b * adjMat G a c) = adjMat G a b * 6 := by
      intro a b; rw [sumFin_mul_left, srg16_sum_adj h]
    simp only [h1, sumFin_mul_right, srg16_sum_adj h, sumFin_const]; rfl
  · -- ttt (K3)
    simp only [↓reduceIte]
    have h1 : ∀ a b, sumFin (fun c => adjMat G a b * adjMat G a c * adjMat G b c) =
        adjMat G a b * ((if a = b then 4 else 0) + 2) := by
      intro a b
      have h2 : (fun c => adjMat G a b * adjMat G a c * adjMat G b c) =
          (fun c => adjMat G a b * (adjMat G a c * adjMat G b c)) :=
        funext (fun c => Int.mul_assoc _ _ _)
      rw [h2, sumFin_mul_left, srg16_sum_adj_mul_sym h]
    have h3 : ∀ a b, adjMat G a b * ((if a = b then 4 else 0) + 2) = 2 * adjMat G a b := by
      intro a b
      by_cases hab : a = b
      · subst hab; rw [adjMat_diag_zero]; simp
      · simp [hab]; omega
    simp only [h1, h3, sumFin_mul_left, srg16_sum_adj h, sumFin_const]; rfl

-- Exact evaluation of ALL 2-vertex edge-subset sums for ANY srg(16, 6, 2, 2)
def hom2Val (e01 : Bool) : Int := if e01 then 96 else 256

def hom2Int (G : SimpleGraph 16) (e01 : Bool) : Int :=
  sumFin (fun a => sumFin (fun b => edgeFac G e01 a b))

theorem srg16_hom2Int_eq {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (e01 : Bool) :
    hom2Int G e01 = hom2Val e01 := by
  cases e01 <;> unfold hom2Int hom2Val edgeFac
  · simp only [Bool.false_eq_true, ↓reduceIte, sumFin_const]; rfl
  · simp only [↓reduceIte, srg16_sum_adj h, sumFin_const]; rfl

-- Bridge: connect homCount F G (for arbitrary binary relation F on Fin k, k <= 3) to hom2Int / hom3Int
theorem homCount_zero {G : SimpleGraph 16} (F : Fin 0 → Fin 0 → Bool) :
    homCount F G = 1 := by
  unfold homCount sumMaps isHomBool; rfl

theorem homCount_one {G : SimpleGraph 16} (F : Fin 1 → Fin 1 → Bool) :
    homCount F G = if F ⟨0, by omega⟩ ⟨0, by omega⟩ then 0 else 16 := by
  simp only [homCount, sumMaps]
  have h1 : ∀ v : Fin 16,
      (if isHomBool F G (finCons v fun i => Fin.elim0 i) = true then 1 else 0) =
      (if F ⟨0, by omega⟩ ⟨0, by omega⟩ then 0 else 1) := by
    intro v
    cases hF : F ⟨0, by omega⟩ ⟨0, by omega⟩
    · have hb : isHomBool F G (finCons v fun i => Fin.elim0 i) = true := by
        rw [isHomBool_iff]; intro a b hab
        have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega)
        have hb0 : b = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst ha; subst hb0; rw [hF] at hab; cases hab
      simp [hb]
    · have hb : isHomBool F G (finCons v fun i => Fin.elim0 i) = false := by
        cases h : isHomBool F G (finCons v fun i => Fin.elim0 i)
        · rfl
        · rw [isHomBool_iff] at h
          have := h ⟨0, by omega⟩ ⟨0, by omega⟩ hF
          rw [G.loopless] at this; cases this
      simp [hb]
  rw [sumFinNat_congr h1]
  cases F ⟨0, by omega⟩ ⟨0, by omega⟩ <;> decide

theorem homCount_two_int {G : SimpleGraph 16} (F : Fin 2 → Fin 2 → Bool) :
    (homCount F G : Int) =
      if F ⟨0, by omega⟩ ⟨0, by omega⟩ || F ⟨1, by omega⟩ ⟨1, by omega⟩ then 0
      else hom2Int G (F ⟨0, by omega⟩ ⟨1, by omega⟩ || F ⟨1, by omega⟩ ⟨0, by omega⟩) := by
  simp only [homCount, sumMaps, hom2Int]
  rw [← sumFin_ofNat]
  have houter : ∀ v0 : Fin 16,
      (sumFinNat (fun v1 => if isHomBool F G (finCons v0 (finCons v1 fun i => Fin.elim0 i)) then 1 else 0) : Int) =
      sumFin (fun v1 =>
        if F ⟨0, by omega⟩ ⟨0, by omega⟩ || F ⟨1, by omega⟩ ⟨1, by omega⟩ then (0 : Int)
        else edgeFac G (F ⟨0, by omega⟩ ⟨1, by omega⟩ || F ⟨1, by omega⟩ ⟨0, by omega⟩) v0 v1) := by
    intro v0
    rw [← sumFin_ofNat]
    apply sumFin_congr; intro v1
    let φ := finCons v0 (finCons v1 fun i => Fin.elim0 i)
    change ((if isHomBool F G φ = true then 1 else 0 : Nat) : Int) = _
    by_cases hloop : (F ⟨0, by omega⟩ ⟨0, by omega⟩ || F ⟨1, by omega⟩ ⟨1, by omega⟩) = true
    · rw [if_pos hloop]
      have hfalse : isHomBool F G φ = false := by
        cases h : isHomBool F G φ
        · rfl
        · rw [isHomBool_iff] at h
          rcases Bool.or_eq_true_iff.mp hloop with h0 | h1
          · have := h ⟨0, by omega⟩ ⟨0, by omega⟩ h0; rw [G.loopless] at this; cases this
          · have := h ⟨1, by omega⟩ ⟨1, by omega⟩ h1; rw [G.loopless] at this; cases this
      rw [hfalse]; rfl
    · rw [if_neg hloop]
      have h00 : F ⟨0, by omega⟩ ⟨0, by omega⟩ = false := by
        cases h : F ⟨0, by omega⟩ ⟨0, by omega⟩ <;> simp_all
      have h11 : F ⟨1, by omega⟩ ⟨1, by omega⟩ = false := by
        cases h : F ⟨1, by omega⟩ ⟨1, by omega⟩ <;> simp_all
      unfold edgeFac adjMat
      cases he : F ⟨0, by omega⟩ ⟨1, by omega⟩ || F ⟨1, by omega⟩ ⟨0, by omega⟩
      · have h01 : F ⟨0, by omega⟩ ⟨1, by omega⟩ = false := by
          cases h : F ⟨0, by omega⟩ ⟨1, by omega⟩ <;> simp_all
        have h10 : F ⟨1, by omega⟩ ⟨0, by omega⟩ = false := by
          cases h : F ⟨1, by omega⟩ ⟨0, by omega⟩ <;> simp_all
        have htrue : isHomBool F G φ = true := by
          rw [isHomBool_iff]; intro a b hab
          rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
          have : (av = 0 ∨ av = 1) ∧ (bv = 0 ∨ bv = 1) := by omega
          rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all
        rw [htrue]; rfl
      · have hiff : isHomBool F G φ = G.adj v0 v1 := by
          cases hG : G.adj v0 v1
          · cases h : isHomBool F G φ
            · rfl
            · rw [isHomBool_iff] at h
              rcases Bool.or_eq_true_iff.mp he with h01 | h10
              · have := h ⟨0, by omega⟩ ⟨1, by omega⟩ h01; change G.adj v0 v1 = true at this; rw [hG] at this; cases this
              · have := h ⟨1, by omega⟩ ⟨0, by omega⟩ h10; change G.adj v1 v0 = true at this; rw [G.symm, hG] at this; cases this
          · rw [isHomBool_iff]; intro a b hab
            rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
            have : (av = 0 ∨ av = 1) ∧ (bv = 0 ∨ bv = 1) := by omega
            rcases this with ⟨rfl | rfl, rfl | rfl⟩
            · simp_all
            · exact hG
            · change G.adj v1 v0 = true; rw [G.symm]; exact hG
            · simp_all
        rw [hiff]; cases G.adj v0 v1 <;> rfl
  rw [sumFin_congr houter]
  by_cases hloop : (F ⟨0, by omega⟩ ⟨0, by omega⟩ || F ⟨1, by omega⟩ ⟨1, by omega⟩) = true
  · simp only [hloop, ↓reduceIte, sumFin_zero]
  · simp only [hloop, Bool.false_eq_true, ↓reduceIte]

theorem homCount_three_int {G : SimpleGraph 16} (F : Fin 3 → Fin 3 → Bool) :
    (homCount F G : Int) =
      if F ⟨0, by omega⟩ ⟨0, by omega⟩ || F ⟨1, by omega⟩ ⟨1, by omega⟩ || F ⟨2, by omega⟩ ⟨2, by omega⟩ then 0
      else hom3Int G
        (F ⟨0, by omega⟩ ⟨1, by omega⟩ || F ⟨1, by omega⟩ ⟨0, by omega⟩)
        (F ⟨0, by omega⟩ ⟨2, by omega⟩ || F ⟨2, by omega⟩ ⟨0, by omega⟩)
        (F ⟨1, by omega⟩ ⟨2, by omega⟩ || F ⟨2, by omega⟩ ⟨1, by omega⟩) := by
  simp only [homCount, sumMaps, hom3Int]
  rw [← sumFin_ofNat]
  let hasLoop := F ⟨0, by omega⟩ ⟨0, by omega⟩ || F ⟨1, by omega⟩ ⟨1, by omega⟩ || F ⟨2, by omega⟩ ⟨2, by omega⟩
  let e01 := F ⟨0, by omega⟩ ⟨1, by omega⟩ || F ⟨1, by omega⟩ ⟨0, by omega⟩
  let e02 := F ⟨0, by omega⟩ ⟨2, by omega⟩ || F ⟨2, by omega⟩ ⟨0, by omega⟩
  let e12 := F ⟨1, by omega⟩ ⟨2, by omega⟩ || F ⟨2, by omega⟩ ⟨1, by omega⟩
  have hstep : ∀ v0 : Fin 16,
      (sumFinNat (fun v1 => sumFinNat (fun v2 =>
        if isHomBool F G (finCons v0 (finCons v1 (finCons v2 fun i => Fin.elim0 i))) then 1 else 0)) : Int) =
      sumFin (fun v1 => sumFin (fun v2 =>
        if hasLoop then (0 : Int) else edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2)) := by
    intro v0
    rw [← sumFin_ofNat]; apply sumFin_congr; intro v1
    rw [← sumFin_ofNat]; apply sumFin_congr; intro v2
    let φ := finCons v0 (finCons v1 (finCons v2 fun i => Fin.elim0 i))
    change ((if isHomBool F G φ = true then 1 else 0 : Nat) : Int) = _
    by_cases hl : hasLoop = true
    · rw [if_pos hl]
      have hfalse : isHomBool F G φ = false := by
        cases h : isHomBool F G φ
        · rfl
        · rw [isHomBool_iff] at h
          rcases Bool.or_eq_true_iff.mp hl with h01 | h2
          · rcases Bool.or_eq_true_iff.mp h01 with h0 | h1
            · have := h ⟨0, by omega⟩ ⟨0, by omega⟩ h0; rw [G.loopless] at this; cases this
            · have := h ⟨1, by omega⟩ ⟨1, by omega⟩ h1; rw [G.loopless] at this; cases this
          · have := h ⟨2, by omega⟩ ⟨2, by omega⟩ h2; rw [G.loopless] at this; cases this
      rw [hfalse]; rfl
    · rw [if_neg hl]
      have h00 : F ⟨0, by omega⟩ ⟨0, by omega⟩ = false := by
        cases h : F ⟨0, by omega⟩ ⟨0, by omega⟩ <;> simp_all [hasLoop]
      have h11 : F ⟨1, by omega⟩ ⟨1, by omega⟩ = false := by
        cases h : F ⟨1, by omega⟩ ⟨1, by omega⟩ <;> simp_all [hasLoop]
      have h22 : F ⟨2, by omega⟩ ⟨2, by omega⟩ = false := by
        cases h : F ⟨2, by omega⟩ ⟨2, by omega⟩ <;> simp_all [hasLoop]
      have hiff : isHomBool F G φ =
          ((!e01 || G.adj v0 v1) && (!e02 || G.adj v0 v2) && (!e12 || G.adj v1 v2)) := by
        have hprop : isHomBool F G φ = true ↔
            ((!e01 || G.adj v0 v1) && (!e02 || G.adj v0 v2) && (!e12 || G.adj v1 v2)) = true := by
          rw [isHomBool_iff]
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          constructor
          · intro h
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · cases he : e01
              · exact Or.inl rfl
              · right; rcases Bool.or_eq_true_iff.mp he with h1 | h2
                · exact h ⟨0, by omega⟩ ⟨1, by omega⟩ h1
                · rw [G.symm]; exact h ⟨1, by omega⟩ ⟨0, by omega⟩ h2
            · cases he : e02
              · exact Or.inl rfl
              · right; rcases Bool.or_eq_true_iff.mp he with h1 | h2
                · exact h ⟨0, by omega⟩ ⟨2, by omega⟩ h1
                · rw [G.symm]; exact h ⟨2, by omega⟩ ⟨0, by omega⟩ h2
            · cases he : e12
              · exact Or.inl rfl
              · right; rcases Bool.or_eq_true_iff.mp he with h1 | h2
                · exact h ⟨1, by omega⟩ ⟨2, by omega⟩ h1
                · rw [G.symm]; exact h ⟨2, by omega⟩ ⟨1, by omega⟩ h2
          · rintro ⟨⟨c01, c02⟩, c12⟩ ⟨av, ha⟩ ⟨bv, hb⟩ hab
            have : (av = 0 ∨ av = 1 ∨ av = 2) ∧ (bv = 0 ∨ bv = 1 ∨ bv = 2) := by omega
            rcases this with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
            · rw [h00] at hab; cases hab
            · rcases c01 with he | hg
              · have : e01 = true := Bool.or_eq_true_iff.mpr (Or.inl hab)
                rw [this] at he; cases he
              · exact hg
            · rcases c02 with he | hg
              · have : e02 = true := Bool.or_eq_true_iff.mpr (Or.inl hab)
                rw [this] at he; cases he
              · exact hg
            · rcases c01 with he | hg
              · have : e01 = true := Bool.or_eq_true_iff.mpr (Or.inr hab)
                rw [this] at he; cases he
              · change G.adj v1 v0 = true; rw [G.symm]; exact hg
            · rw [h11] at hab; cases hab
            · rcases c12 with he | hg
              · have : e12 = true := Bool.or_eq_true_iff.mpr (Or.inl hab)
                rw [this] at he; cases he
              · exact hg
            · rcases c02 with he | hg
              · have : e02 = true := Bool.or_eq_true_iff.mpr (Or.inr hab)
                rw [this] at he; cases he
              · change G.adj v2 v0 = true; rw [G.symm]; exact hg
            · rcases c12 with he | hg
              · have : e12 = true := Bool.or_eq_true_iff.mpr (Or.inr hab)
                rw [this] at he; cases he
              · change G.adj v2 v1 = true; rw [G.symm]; exact hg
            · rw [h22] at hab; cases hab
        cases hL : isHomBool F G φ <;>
        cases hR : ((!e01 || G.adj v0 v1) && (!e02 || G.adj v0 v2) && (!e12 || G.adj v1 v2)) <;>
        simp_all
      rw [hiff]
      unfold edgeFac adjMat
      cases e01 <;> cases e02 <;> cases e12 <;>
      cases G.adj v0 v1 <;> cases G.adj v0 v2 <;> cases G.adj v1 v2 <;> rfl
  rw [sumFin_congr hstep]
  change (sumFin fun v0 => sumFin fun v1 => sumFin fun v2 =>
      if hasLoop = true then (0 : Int) else edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2) =
    if hasLoop = true then 0 else
      sumFin fun a => sumFin fun b => sumFin fun c => edgeFac G e01 a b * edgeFac G e02 a c * edgeFac G e12 b c
  by_cases hl : hasLoop = true
  · simp only [hl, ↓reduceIte, sumFin_zero]
  · simp only [hl, Bool.false_eq_true, ↓reduceIte]

-- UNIVERSAL NEGATIVE RESULT FOR OPEN PROBLEM 1:
-- Every pattern F on k <= 3 vertices (arbitrary binary relation!) has IDENTICAL
-- homomorphism count on ANY two srg(16, 6, 2, 2) graphs (in particular G_S and G_R)!
theorem srg16_hom_le3_eq {G₁ G₂ : SimpleGraph 16}
    (h₁ : IsSRG 16 6 2 2 G₁) (h₂ : IsSRG 16 6 2 2 G₂)
    (k : Nat) (hk : k ≤ 3) (F : Fin k → Fin k → Bool) :
    homCount F G₁ = homCount F G₂ := by
  match k with
  | 0 => rw [homCount_zero, homCount_zero]
  | 1 => rw [homCount_one, homCount_one]
  | 2 =>
    have e1 := homCount_two_int (G := G₁) F
    have e2 := homCount_two_int (G := G₂) F
    rw [srg16_hom2Int_eq h₁] at e1
    rw [srg16_hom2Int_eq h₂] at e2
    omega
  | 3 =>
    have e1 := homCount_three_int (G := G₁) F
    have e2 := homCount_three_int (G := G₂) F
    rw [srg16_hom3Int_eq h₁] at e1
    rw [srg16_hom3Int_eq h₂] at e2
    omega
  | k + 4 => omega

theorem shrikhande_rook4_hom_le3_eq (k : Nat) (hk : k ≤ 3) (F : Fin k → Fin k → Bool) :
    homCount F shrikhande = homCount F rook4 :=
  srg16_hom_le3_eq shrikhande_isSRG rook4_isSRG k hk F

-- ============================================================================
-- Complete Classification of ALL 4-Vertex Simple Graphs (All 64 Labeled / 11 Classes)
-- ============================================================================

def hom4Int (G : SimpleGraph 16) (e01 e02 e03 e12 e13 e23 : Bool) : Int :=
  sumFin (fun v0 => sumFin (fun v1 => sumFin (fun v2 => sumFin (fun v3 =>
    edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e03 v0 v3 *
    edgeFac G e12 v1 v2 * edgeFac G e13 v1 v3 * edgeFac G e23 v2 v3))))

-- Helper: when identifying two vertices a = b in a 3-vertex edge-factor sum
theorem srg16_hom3_id01 {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (e01 e02 e12 : Bool) :
    sumFin (fun a => sumFin (fun c =>
      edgeFac G e01 a a * edgeFac G e02 a c * edgeFac G e12 a c)) =
    if e01 then 0 else hom2Val (e02 || e12) := by
  cases e01
  · simp only [Bool.false_eq_true, ↓reduceIte, edgeFac, Int.one_mul]
    have hmerge : ∀ a c, (if e02 then adjMat G a c else 1) * (if e12 then adjMat G a c else 1) =
        edgeFac G (e02 || e12) a c := by
      intro a c; cases e02 <;> cases e12 <;> unfold edgeFac
      · simp
      · simp
      · simp
      · simp [adjMat_sq_entry]
    simp only [hmerge]
    exact srg16_hom2Int_eq h (e02 || e12)
  · simp only [↓reduceIte, edgeFac, adjMat_diag_zero, Int.zero_mul, sumFin_zero]

-- Universal formula for hom4Int when vertex 3 has degree <= 2 (i.e. !(e03 && e13 && e23))
def hom4ValDeg3 (e01 e02 e03 e12 e13 e23 : Bool) : Int :=
  match e03, e13, e23 with
  | false, false, false => 16 * hom3Val e01 e02 e12
  | true,  false, false => 6 * hom3Val e01 e02 e12
  | false, true,  false => 6 * hom3Val e01 e02 e12
  | false, false, true  => 6 * hom3Val e01 e02 e12
  | true,  true,  false => 4 * (if e01 then 0 else hom2Val (e02 || e12)) + 2 * hom3Val e01 e02 e12
  | true,  false, true  => 4 * (if e02 then 0 else hom2Val (e01 || e12)) + 2 * hom3Val e01 e02 e12
  | false, true,  true  => 4 * (if e12 then 0 else hom2Val (e01 || e02)) + 2 * hom3Val e01 e02 e12
  | true,  true,  true  => 0  -- unused when !(e03 && e13 && e23)

theorem srg16_hom4Int_deg3_le_2 {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G)
    (e01 e02 e03 e12 e13 e23 : Bool) (hdeg : (e03 && e13 && e23) = false) :
    hom4Int G e01 e02 e03 e12 e13 e23 = hom4ValDeg3 e01 e02 e03 e12 e13 e23 := by
  have hfactor : ∀ v0 v1 v2,
      sumFin (fun v3 =>
        edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e03 v0 v3 *
        edgeFac G e12 v1 v2 * edgeFac G e13 v1 v3 * edgeFac G e23 v2 v3) =
      (edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2) *
      sumFin (fun v3 => edgeFac G e03 v0 v3 * edgeFac G e13 v1 v3 * edgeFac G e23 v2 v3) := by
    intro v0 v1 v2
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro v3
    have hmul : ∀ a b c d e f : Int, a * b * c * d * e * f = (a * b * d) * (c * e * f) := by
      intro a b c d e f
      calc a * b * c * d * e * f
          = ((a * b) * (c * d)) * (e * f) := by simp only [Int.mul_assoc]
        _ = ((a * b) * (d * c)) * (e * f) := by rw [Int.mul_comm c d]
        _ = (a * b * d) * (c * e * f) := by simp only [Int.mul_assoc]
    exact hmul _ _ _ _ _ _
  unfold hom4Int
  simp only [hfactor]
  cases e03 <;> cases e13 <;> cases e23
  · -- fff: sum over v3 = 16
    have hv3 : ∀ v0 v1 v2, sumFin (fun v3 => edgeFac G false v0 v3 * edgeFac G false v1 v3 * edgeFac G false v2 v3) = 16 := by
      intro v0 v1 v2; simp [edgeFac, sumFin_const]
    simp only [hv3, sumFin_mul_right]
    rw [Int.mul_comm]; exact congrArg (16 * ·) (srg16_hom3Int_eq h e01 e02 e12)
  · -- fft: sum over v3 = 6
    have hv3 : ∀ v0 v1 v2, sumFin (fun v3 => edgeFac G false v0 v3 * edgeFac G false v1 v3 * edgeFac G true v2 v3) = 6 := by
      intro v0 v1 v2; simp only [edgeFac, Bool.false_eq_true, ↓reduceIte, Int.one_mul]; exact srg16_sum_adj h v2
    simp only [hv3, sumFin_mul_right]
    rw [Int.mul_comm]; exact congrArg (6 * ·) (srg16_hom3Int_eq h e01 e02 e12)
  · -- ftf: sum over v3 = 6
    have hv3 : ∀ v0 v1 v2, sumFin (fun v3 => edgeFac G false v0 v3 * edgeFac G true v1 v3 * edgeFac G false v2 v3) = 6 := by
      intro v0 v1 v2; simp only [edgeFac, Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.mul_one]; exact srg16_sum_adj h v1
    simp only [hv3, sumFin_mul_right]
    rw [Int.mul_comm]; exact congrArg (6 * ·) (srg16_hom3Int_eq h e01 e02 e12)
  · -- ftt: sum over v3 = 4*delta(v1, v2) + 2
    have hv3 : ∀ v0 v1 v2, sumFin (fun v3 => edgeFac G false v0 v3 * edgeFac G true v1 v3 * edgeFac G true v2 v3) =
        (if v1 = v2 then 4 else 0) + 2 := by
      intro v0 v1 v2
      simp only [edgeFac, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      exact srg16_sum_adj_mul_sym h v1 v2
    simp only [hv3, Int.mul_add, sumFin_add]
    have hpart2 : sumFin (fun v0 => sumFin (fun v1 => sumFin (fun v2 =>
        edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * 2))) = 2 * hom3Val e01 e02 e12 := by
      simp only [sumFin_mul_right]; rw [Int.mul_comm]
      exact congrArg (2 * ·) (srg16_hom3Int_eq h e01 e02 e12)
    have hpart1 : sumFin (fun v0 => sumFin (fun v1 => sumFin (fun v2 =>
        edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * (if v1 = v2 then 4 else 0)))) =
        4 * (if e12 then 0 else hom2Val (e01 || e02)) := by
      have hid : ∀ v0 v1, sumFin (fun v2 =>
          edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * (if v1 = v2 then 4 else 0)) =
          4 * (edgeFac G e12 v1 v1 * edgeFac G e01 v1 v0 * edgeFac G e02 v1 v0) := by
        intro v0 v1
        have heq : (fun v2 => edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * (if v1 = v2 then 4 else 0)) =
            (fun v2 => if v1 = v2 then edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * 4 else 0) := by
          funext v2; split <;> simp
        rw [heq, sumFin_delta_right]
        have hs1 : edgeFac G e01 v0 v1 = edgeFac G e01 v1 v0 := by cases e01 <;> simp [edgeFac, adjMat_symm]
        have hs2 : edgeFac G e02 v0 v1 = edgeFac G e02 v1 v0 := by cases e02 <;> simp [edgeFac, adjMat_symm]
        rw [hs1, hs2]
        have hm : ∀ a b c : Int, a * b * c * 4 = 4 * (c * a * b) := by
          intro a b c; rw [Int.mul_comm _ 4]; congr 1; rw [Int.mul_comm (a * b) c, Int.mul_assoc]
        exact hm _ _ _
      simp only [hid, sumFin_mul_left]
      rw [sumFin_swap]
      exact congrArg (4 * ·) (srg16_hom3_id01 h e12 e01 e02)
    rw [hpart1, hpart2]; rfl
  · -- tff: sum over v3 = 6
    have hv3 : ∀ v0 v1 v2, sumFin (fun v3 => edgeFac G true v0 v3 * edgeFac G false v1 v3 * edgeFac G false v2 v3) = 6 := by
      intro v0 v1 v2; simp only [edgeFac, Bool.false_eq_true, ↓reduceIte, Int.mul_one]; exact srg16_sum_adj h v0
    simp only [hv3, sumFin_mul_right]
    rw [Int.mul_comm]; exact congrArg (6 * ·) (srg16_hom3Int_eq h e01 e02 e12)
  · -- tft: sum over v3 = 4*delta(v0, v2) + 2
    have hv3 : ∀ v0 v1 v2, sumFin (fun v3 => edgeFac G true v0 v3 * edgeFac G false v1 v3 * edgeFac G true v2 v3) =
        (if v0 = v2 then 4 else 0) + 2 := by
      intro v0 v1 v2
      simp only [edgeFac, Bool.false_eq_true, ↓reduceIte, Int.mul_one]
      exact srg16_sum_adj_mul_sym h v0 v2
    simp only [hv3, Int.mul_add, sumFin_add]
    have hpart2 : sumFin (fun v0 => sumFin (fun v1 => sumFin (fun v2 =>
        edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * 2))) = 2 * hom3Val e01 e02 e12 := by
      simp only [sumFin_mul_right]; rw [Int.mul_comm]
      exact congrArg (2 * ·) (srg16_hom3Int_eq h e01 e02 e12)
    have hpart1 : sumFin (fun v0 => sumFin (fun v1 => sumFin (fun v2 =>
        edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * (if v0 = v2 then 4 else 0)))) =
        4 * (if e02 then 0 else hom2Val (e01 || e12)) := by
      have hid : ∀ v0 v1, sumFin (fun v2 =>
          edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * (if v0 = v2 then 4 else 0)) =
          4 * (edgeFac G e02 v0 v0 * edgeFac G e01 v0 v1 * edgeFac G e12 v0 v1) := by
        intro v0 v1
        have heq : (fun v2 => edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * (if v0 = v2 then 4 else 0)) =
            (fun v2 => if v0 = v2 then edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * 4 else 0) := by
          funext v2; split <;> simp
        rw [heq, sumFin_delta_right]
        have hs : edgeFac G e12 v1 v0 = edgeFac G e12 v0 v1 := by cases e12 <;> simp [edgeFac, adjMat_symm]
        rw [hs]
        have hm : ∀ a b c : Int, a * b * c * 4 = 4 * (b * a * c) := by
          intro a b c; rw [Int.mul_comm _ 4]; congr 1; rw [Int.mul_comm a b]
        exact hm _ _ _
      simp only [hid, sumFin_mul_left]
      exact congrArg (4 * ·) (srg16_hom3_id01 h e02 e01 e12)
    rw [hpart1, hpart2]; rfl
  · -- ttf: sum over v3 = 4*delta(v0, v1) + 2
    have hv3 : ∀ v0 v1 v2, sumFin (fun v3 => edgeFac G true v0 v3 * edgeFac G true v1 v3 * edgeFac G false v2 v3) =
        (if v0 = v1 then 4 else 0) + 2 := by
      intro v0 v1 v2
      simp only [edgeFac, Bool.false_eq_true, ↓reduceIte, Int.mul_one]
      exact srg16_sum_adj_mul_sym h v0 v1
    simp only [hv3, Int.mul_add, sumFin_add]
    have hpart2 : sumFin (fun v0 => sumFin (fun v1 => sumFin (fun v2 =>
        edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * 2))) = 2 * hom3Val e01 e02 e12 := by
      simp only [sumFin_mul_right]; rw [Int.mul_comm]
      exact congrArg (2 * ·) (srg16_hom3Int_eq h e01 e02 e12)
    have hpart1 : sumFin (fun v0 => sumFin (fun v1 => sumFin (fun v2 =>
        edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * (if v0 = v1 then 4 else 0)))) =
        4 * (if e01 then 0 else hom2Val (e02 || e12)) := by
      have hid : ∀ v0, sumFin (fun v1 => sumFin (fun v2 =>
          edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * (if v0 = v1 then 4 else 0))) =
          4 * sumFin (fun v2 => edgeFac G e01 v0 v0 * edgeFac G e02 v0 v2 * edgeFac G e12 v0 v2) := by
        intro v0
        have heq : ∀ v1, sumFin (fun v2 =>
            edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2 * (if v0 = v1 then 4 else 0)) =
            if v0 = v1 then 4 * sumFin (fun v2 => edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e12 v1 v2) else 0 := by
          intro v1
          by_cases h01 : v0 = v1
          · simp only [h01, ↓reduceIte]; rw [sumFin_mul_right, Int.mul_comm]
          · simp only [h01, ↓reduceIte, Int.mul_zero, sumFin_zero]
        simp only [heq]; exact sumFin_delta_right v0 _
      simp only [hid, sumFin_mul_left]
      exact congrArg (4 * ·) (srg16_hom3_id01 h e01 e02 e12)
    rw [hpart1, hpart2]; rfl
  · -- ttt: contradicts hdeg
    simp at hdeg

-- Symmetry of hom4Int under swapping vertex 0 <-> 3 and vertex 1 <-> 3
theorem hom4Int_swap03 (G : SimpleGraph 16) (e01 e02 e03 e12 e13 e23 : Bool) :
    hom4Int G e01 e02 e03 e12 e13 e23 = hom4Int G e13 e23 e03 e12 e01 e02 := by
  unfold hom4Int
  rw [sumFin_swap]
  have s1 : ∀ v1, sumFin (fun v0 => sumFin (fun v2 => sumFin (fun v3 =>
      edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e03 v0 v3 *
      edgeFac G e12 v1 v2 * edgeFac G e13 v1 v3 * edgeFac G e23 v2 v3))) =
      sumFin (fun v2 => sumFin (fun v3 => sumFin (fun v0 =>
      edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e03 v0 v3 *
      edgeFac G e12 v1 v2 * edgeFac G e13 v1 v3 * edgeFac G e23 v2 v3))) := by
    intro v1
    rw [sumFin_swap]
    apply sumFin_congr; intro v2; rw [sumFin_swap]
  simp only [s1]
  have s2 : ∀ v1, sumFin (fun v2 => sumFin (fun v3 => sumFin (fun v0 =>
      edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e03 v0 v3 *
      edgeFac G e12 v1 v2 * edgeFac G e13 v1 v3 * edgeFac G e23 v2 v3))) =
      sumFin (fun v3 => sumFin (fun v2 => sumFin (fun v0 =>
      edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e03 v0 v3 *
      edgeFac G e12 v1 v2 * edgeFac G e13 v1 v3 * edgeFac G e23 v2 v3))) := by
    intro v1; rw [sumFin_swap]
  simp only [s2]
  rw [sumFin_swap]
  apply sumFin_congr; intro v3; apply sumFin_congr; intro v1
  apply sumFin_congr; intro v2; apply sumFin_congr; intro v0
  have hsym : ∀ b u v, edgeFac G b u v = edgeFac G b v u := by
    intro b u v; cases b <;> simp [edgeFac, adjMat_symm]
  rw [hsym e01 v0 v1, hsym e02 v0 v2, hsym e03 v0 v3, hsym e13 v1 v3, hsym e23 v2 v3]
  have hreord : ∀ a b c d e f : Int, a * b * c * d * e * f = e * f * c * d * a * b := by
    intro a b c d e f
    calc a * b * c * d * e * f
        = ((a * b) * (c * d)) * (e * f) := by simp only [Int.mul_assoc]
      _ = (e * f) * ((a * b) * (c * d)) := Int.mul_comm _ _
      _ = (e * f) * ((c * d) * (a * b)) := by rw [Int.mul_comm (a * b) (c * d)]
      _ = e * f * c * d * a * b := by simp only [Int.mul_assoc]
  exact hreord _ _ _ _ _ _

theorem hom4Int_swap13 (G : SimpleGraph 16) (e01 e02 e03 e12 e13 e23 : Bool) :
    hom4Int G e01 e02 e03 e12 e13 e23 = hom4Int G e03 e02 e01 e23 e13 e12 := by
  unfold hom4Int
  apply sumFin_congr; intro v0
  rw [sumFin_swap]
  have s1 : ∀ v2, sumFin (fun v1 => sumFin (fun v3 =>
      edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e03 v0 v3 *
      edgeFac G e12 v1 v2 * edgeFac G e13 v1 v3 * edgeFac G e23 v2 v3)) =
      sumFin (fun v3 => sumFin (fun v1 =>
      edgeFac G e01 v0 v1 * edgeFac G e02 v0 v2 * edgeFac G e03 v0 v3 *
      edgeFac G e12 v1 v2 * edgeFac G e13 v1 v3 * edgeFac G e23 v2 v3)) := by
    intro v2; rw [sumFin_swap]
  simp only [s1]
  rw [sumFin_swap]
  apply sumFin_congr; intro v3; apply sumFin_congr; intro v2; apply sumFin_congr; intro v1
  have hsym : ∀ b u v, edgeFac G b u v = edgeFac G b v u := by
    intro b u v; cases b <;> simp [edgeFac, adjMat_symm]
  rw [hsym e12 v1 v2, hsym e13 v1 v3, hsym e23 v2 v3]
  have hreord : ∀ a b c d e f : Int, a * b * c * d * e * f = c * b * a * f * e * d := by
    intro a b c d e f
    calc a * b * c * d * e * f
        = (a * b * c) * (d * e * f) := by simp only [Int.mul_assoc]
      _ = (c * b * a) * (f * e * d) := by
          have h1 : a * b * c = c * b * a := by
            rw [Int.mul_comm (a * b) c, Int.mul_comm a b, ← Int.mul_assoc]
          have h2 : d * e * f = f * e * d := by
            rw [Int.mul_comm (d * e) f, Int.mul_comm d e, ← Int.mul_assoc]
          rw [h1, h2]
      _ = c * b * a * f * e * d := by simp only [Int.mul_assoc]
  exact hreord _ _ _ _ _ _

-- ALL 63 non-K4 simple 4-vertex patterns have identical hom4Int on ANY two srg(16, 6, 2, 2) graphs!
theorem srg16_hom4Int_nonK4_eq {G₁ G₂ : SimpleGraph 16}
    (h₁ : IsSRG 16 6 2 2 G₁) (h₂ : IsSRG 16 6 2 2 G₂)
    (e01 e02 e03 e12 e13 e23 : Bool)
    (hnotK4 : (e01 && e02 && e03 && e12 && e13 && e23) = false) :
    hom4Int G₁ e01 e02 e03 e12 e13 e23 = hom4Int G₂ e01 e02 e03 e12 e13 e23 := by
  by_cases h3 : (e03 && e13 && e23) = false
  · rw [srg16_hom4Int_deg3_le_2 h₁ _ _ _ _ _ _ h3, srg16_hom4Int_deg3_le_2 h₂ _ _ _ _ _ _ h3]
  · have h3t : e03 = true ∧ e13 = true ∧ e23 = true := by
      cases e03 <;> cases e13 <;> cases e23 <;> simp_all
    rcases h3t with ⟨rfl, rfl, rfl⟩
    by_cases h01 : e01 = false
    · subst h01
      rw [hom4Int_swap03 G₁, hom4Int_swap03 G₂]
      rw [srg16_hom4Int_deg3_le_2 h₁ _ _ _ _ _ _ (by simp),
          srg16_hom4Int_deg3_le_2 h₂ _ _ _ _ _ _ (by simp)]
    · by_cases h02 : e02 = false
      · subst h02
        rw [hom4Int_swap03 G₁, hom4Int_swap03 G₂]
        rw [srg16_hom4Int_deg3_le_2 h₁ _ _ _ _ _ _ (by simp),
            srg16_hom4Int_deg3_le_2 h₂ _ _ _ _ _ _ (by simp)]
      · have h12 : e12 = false := by
          cases e01 <;> cases e02 <;> cases e12 <;> simp_all
        subst h12
        rw [hom4Int_swap13 G₁, hom4Int_swap13 G₂]
        rw [srg16_hom4Int_deg3_le_2 h₁ _ _ _ _ _ _ (by simp),
            srg16_hom4Int_deg3_le_2 h₂ _ _ _ _ _ _ (by simp)]

-- Bridge from homCount F.adj G to hom4Int G for any SimpleGraph 4
theorem homCount_four_simple_int {G : SimpleGraph 16} (F : SimpleGraph 4) :
    (homCount F.adj G : Int) =
      hom4Int G (F.adj ⟨0, by omega⟩ ⟨1, by omega⟩) (F.adj ⟨0, by omega⟩ ⟨2, by omega⟩)
                (F.adj ⟨0, by omega⟩ ⟨3, by omega⟩) (F.adj ⟨1, by omega⟩ ⟨2, by omega⟩)
                (F.adj ⟨1, by omega⟩ ⟨3, by omega⟩) (F.adj ⟨2, by omega⟩ ⟨3, by omega⟩) := by
  simp only [homCount, sumMaps, hom4Int]
  rw [← sumFin_ofNat]; apply sumFin_congr; intro v0
  rw [← sumFin_ofNat]; apply sumFin_congr; intro v1
  rw [← sumFin_ofNat]; apply sumFin_congr; intro v2
  rw [← sumFin_ofNat]; apply sumFin_congr; intro v3
  let φ := finCons v0 (finCons v1 (finCons v2 (finCons v3 fun i => Fin.elim0 i)))
  let e01 := F.adj ⟨0, by omega⟩ ⟨1, by omega⟩
  let e02 := F.adj ⟨0, by omega⟩ ⟨2, by omega⟩
  let e03 := F.adj ⟨0, by omega⟩ ⟨3, by omega⟩
  let e12 := F.adj ⟨1, by omega⟩ ⟨2, by omega⟩
  let e13 := F.adj ⟨1, by omega⟩ ⟨3, by omega⟩
  let e23 := F.adj ⟨2, by omega⟩ ⟨3, by omega⟩
  have hiff : isHomBool F.adj G φ =
      ((!e01 || G.adj v0 v1) && (!e02 || G.adj v0 v2) && (!e03 || G.adj v0 v3) &&
       (!e12 || G.adj v1 v2) && (!e13 || G.adj v1 v3) && (!e23 || G.adj v2 v3)) := by
    have hprop : isHomBool F.adj G φ = true ↔
        ((!e01 || G.adj v0 v1) && (!e02 || G.adj v0 v2) && (!e03 || G.adj v0 v3) &&
         (!e12 || G.adj v1 v2) && (!e13 || G.adj v1 v3) && (!e23 || G.adj v2 v3)) = true := by
      rw [isHomBool_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · intro h
        refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · cases he : e01
          · exact Or.inl rfl
          · exact Or.inr (h ⟨0, by omega⟩ ⟨1, by omega⟩ he)
        · cases he : e02
          · exact Or.inl rfl
          · exact Or.inr (h ⟨0, by omega⟩ ⟨2, by omega⟩ he)
        · cases he : e03
          · exact Or.inl rfl
          · exact Or.inr (h ⟨0, by omega⟩ ⟨3, by omega⟩ he)
        · cases he : e12
          · exact Or.inl rfl
          · exact Or.inr (h ⟨1, by omega⟩ ⟨2, by omega⟩ he)
        · cases he : e13
          · exact Or.inl rfl
          · exact Or.inr (h ⟨1, by omega⟩ ⟨3, by omega⟩ he)
        · cases he : e23
          · exact Or.inl rfl
          · exact Or.inr (h ⟨2, by omega⟩ ⟨3, by omega⟩ he)
      · rintro ⟨⟨⟨⟨⟨c01, c02⟩, c03⟩, c12⟩, c13⟩, c23⟩ ⟨av, ha⟩ ⟨bv, hb⟩ hab
        have : (av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3) ∧ (bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3) := by omega
        rcases this with ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩
        · rw [F.loopless] at hab; cases hab
        · rcases c01 with he | hg
          · rw [show e01 = true from hab] at he; cases he
          · exact hg
        · rcases c02 with he | hg
          · rw [show e02 = true from hab] at he; cases he
          · exact hg
        · rcases c03 with he | hg
          · rw [show e03 = true from hab] at he; cases he
          · exact hg
        · rw [F.symm] at hab; rcases c01 with he | hg
          · rw [show e01 = true from hab] at he; cases he
          · change G.adj v1 v0 = true; rw [G.symm]; exact hg
        · rw [F.loopless] at hab; cases hab
        · rcases c12 with he | hg
          · rw [show e12 = true from hab] at he; cases he
          · exact hg
        · rcases c13 with he | hg
          · rw [show e13 = true from hab] at he; cases he
          · exact hg
        · rw [F.symm] at hab; rcases c02 with he | hg
          · rw [show e02 = true from hab] at he; cases he
          · change G.adj v2 v0 = true; rw [G.symm]; exact hg
        · rw [F.symm] at hab; rcases c12 with he | hg
          · rw [show e12 = true from hab] at he; cases he
          · change G.adj v2 v1 = true; rw [G.symm]; exact hg
        · rw [F.loopless] at hab; cases hab
        · rcases c23 with he | hg
          · rw [show e23 = true from hab] at he; cases he
          · exact hg
        · rw [F.symm] at hab; rcases c03 with he | hg
          · rw [show e03 = true from hab] at he; cases he
          · change G.adj v3 v0 = true; rw [G.symm]; exact hg
        · rw [F.symm] at hab; rcases c13 with he | hg
          · rw [show e13 = true from hab] at he; cases he
          · change G.adj v3 v1 = true; rw [G.symm]; exact hg
        · rw [F.symm] at hab; rcases c23 with he | hg
          · rw [show e23 = true from hab] at he; cases he
          · change G.adj v3 v2 = true; rw [G.symm]; exact hg
        · rw [F.loopless] at hab; cases hab
    cases hL : isHomBool F.adj G φ <;>
    cases hR : ((!e01 || G.adj v0 v1) && (!e02 || G.adj v0 v2) && (!e03 || G.adj v0 v3) &&
                (!e12 || G.adj v1 v2) && (!e13 || G.adj v1 v3) && (!e23 || G.adj v2 v3)) <;>
    simp_all
  have hiff' : isHomBool F.adj G (finCons v0 (finCons v1 (finCons v2 (finCons v3 fun i => Fin.elim0 i)))) =
      ((!e01 || G.adj v0 v1) && (!e02 || G.adj v0 v2) && (!e03 || G.adj v0 v3) &&
       (!e12 || G.adj v1 v2) && (!e13 || G.adj v1 v3) && (!e23 || G.adj v2 v3)) := hiff
  rw [hiff']
  have hcast : ∀ (b : Bool), Int.ofNat (if b = true then 1 else 0) = if b = true then 1 else 0 := by
    intro b; cases b <;> rfl
  have hfac : ∀ (b g : Bool), (if (!b || g) = true then (1 : Int) else 0) = if b = true then (if g = true then 1 else 0) else 1 := by
    intro b g; cases b <;> cases g <;> rfl
  have hand : ∀ (x y : Bool), (if (x && y) = true then (1 : Int) else 0) = (if x = true then 1 else 0) * (if y = true then 1 else 0) := by
    intro x y; cases x <;> cases y <;> rfl
  change Int.ofNat (if ((!e01 || G.adj v0 v1) && (!e02 || G.adj v0 v2) && (!e03 || G.adj v0 v3) &&
                        (!e12 || G.adj v1 v2) && (!e13 || G.adj v1 v3) && (!e23 || G.adj v2 v3)) = true then 1 else 0) = _
  rw [hcast]
  simp only [hand, hfac, edgeFac, adjMat]
  rfl

def K4 : SimpleGraph 4 where
  adj := fun a b => a != b
  symm := by decide
  loopless := by decide

theorem srg16_hom4_nonK4_eq {G₁ G₂ : SimpleGraph 16}
    (h₁ : IsSRG 16 6 2 2 G₁) (h₂ : IsSRG 16 6 2 2 G₂)
    (F : SimpleGraph 4) (hnotK4 : F.adj ≠ K4.adj) :
    homCount F.adj G₁ = homCount F.adj G₂ := by
  have hbits : (F.adj ⟨0, by omega⟩ ⟨1, by omega⟩ && F.adj ⟨0, by omega⟩ ⟨2, by omega⟩ &&
                F.adj ⟨0, by omega⟩ ⟨3, by omega⟩ && F.adj ⟨1, by omega⟩ ⟨2, by omega⟩ &&
                F.adj ⟨1, by omega⟩ ⟨3, by omega⟩ && F.adj ⟨2, by omega⟩ ⟨3, by omega⟩) = false := by
    cases h : (F.adj ⟨0, by omega⟩ ⟨1, by omega⟩ && F.adj ⟨0, by omega⟩ ⟨2, by omega⟩ &&
               F.adj ⟨0, by omega⟩ ⟨3, by omega⟩ && F.adj ⟨1, by omega⟩ ⟨2, by omega⟩ &&
               F.adj ⟨1, by omega⟩ ⟨3, by omega⟩ && F.adj ⟨2, by omega⟩ ⟨3, by omega⟩)
    · rfl
    · exfalso; apply hnotK4
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
      funext a b
      rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
      have : (av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3) ∧ (bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3) := by omega
      rcases this with ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩
      · exact F.loopless _
      · exact h01
      · exact h02
      · exact h03
      · rw [F.symm]; exact h01
      · exact F.loopless _
      · exact h12
      · exact h13
      · rw [F.symm]; exact h02
      · rw [F.symm]; exact h12
      · exact F.loopless _
      · exact h23
      · rw [F.symm]; exact h03
      · rw [F.symm]; exact h13
      · rw [F.symm]; exact h23
      · exact F.loopless _
  have e1 := homCount_four_simple_int (G := G₁) F
  have e2 := homCount_four_simple_int (G := G₂) F
  have heq := srg16_hom4Int_nonK4_eq h₁ h₂ _ _ _ _ _ _ hbits
  omega

-- Fast K4 homomorphism count via translation symmetry on Z_4 x Z_4!
def shiftZ4 (t u : Fin 16) : Fin 16 :=
  ⟨(((u.val / 4 + t.val / 4) % 4) * 4 + (u.val % 4 + t.val % 4) % 4), by omega⟩

def negZ4 (t : Fin 16) : Fin 16 :=
  ⟨(((4 - t.val / 4) % 4) * 4 + (4 - t.val % 4) % 4), by omega⟩

theorem shiftZ4_inv_left (t u : Fin 16) : shiftZ4 (negZ4 t) (shiftZ4 t u) = u := by
  revert t u; decide

theorem shiftZ4_inv_right (t u : Fin 16) : shiftZ4 t (shiftZ4 (negZ4 t) u) = u := by
  revert t u; decide

theorem shrikhande_shift (t u v : Fin 16) :
    shrikhande.adj (shiftZ4 t u) (shiftZ4 t v) = shrikhande.adj u v := by
  revert t u v; decide

theorem rook4_shift (t u v : Fin 16) :
    rook4.adj (shiftZ4 t u) (shiftZ4 t v) = rook4.adj u v := by
  revert t u v; decide

def k4From (G : SimpleGraph 16) (a : Fin 16) : Int :=
  sumFin (fun b => if G.adj a b then
    sumFin (fun c => if G.adj a c && G.adj b c then
      sumFin (fun d => if G.adj a d && G.adj b d && G.adj c d then 1 else 0)
    else 0)
  else 0)

theorem hom4Int_K4_eq_k4From (G : SimpleGraph 16) :
    hom4Int G true true true true true true = sumFin (fun a => k4From G a) := by
  unfold hom4Int k4From
  apply sumFin_congr; intro a
  apply sumFin_congr; intro b
  cases hab : G.adj a b
  · simp only [Bool.false_eq_true, ↓reduceIte, edgeFac, adjMat, hab, Int.zero_mul, sumFin_zero]
  · simp only [↓reduceIte]
    apply sumFin_congr; intro c
    cases hac : G.adj a c <;> cases hbc : G.adj b c
    · simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte, edgeFac, adjMat, hab, hac, hbc,
                 Int.zero_mul, Int.mul_zero, sumFin_zero]
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, edgeFac, adjMat, hab, hac, hbc,
                 Int.zero_mul, Int.mul_zero, sumFin_zero]
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, edgeFac, adjMat, hab, hac, hbc,
                 Int.zero_mul, Int.mul_zero, sumFin_zero]
    · simp only [Bool.and_self, ↓reduceIte]
      apply sumFin_congr; intro d
      unfold edgeFac adjMat
      cases G.adj a d <;> cases G.adj b d <;> cases G.adj c d <;>
      simp [hab, hac, hbc]

theorem k4From_shift {G : SimpleGraph 16} (hshift : ∀ t u v, G.adj (shiftZ4 t u) (shiftZ4 t v) = G.adj u v)
    (a : Fin 16) : k4From G a = k4From G ⟨0, by omega⟩ := by
  have ha0 : shiftZ4 (negZ4 a) a = ⟨0, by omega⟩ := by revert a; decide
  have hstep : k4From G (shiftZ4 (negZ4 a) a) = k4From G a := by
    unfold k4From
    rw [← sumFin_bij (shiftZ4 (negZ4 a)) (shiftZ4 a) (shiftZ4_inv_left a) (shiftZ4_inv_right a)]
    apply sumFin_congr; intro b
    rw [hshift (negZ4 a) a b]
    cases G.adj a b
    · rfl
    · simp only [↓reduceIte]
      rw [← sumFin_bij (shiftZ4 (negZ4 a)) (shiftZ4 a) (shiftZ4_inv_left a) (shiftZ4_inv_right a)]
      apply sumFin_congr; intro c
      rw [hshift (negZ4 a) a c, hshift (negZ4 a) b c]
      cases G.adj a c && G.adj b c
      · rfl
      · simp only [↓reduceIte]
        rw [← sumFin_bij (shiftZ4 (negZ4 a)) (shiftZ4 a) (shiftZ4_inv_left a) (shiftZ4_inv_right a)]
        apply sumFin_congr; intro d
        rw [hshift (negZ4 a) a d, hshift (negZ4 a) b d, hshift (negZ4 a) c d]
  rw [← hstep, ha0]

theorem k4From_shrikhande_zero : k4From shrikhande ⟨0, by omega⟩ = 0 := by decide
theorem k4From_rook4_zero : k4From rook4 ⟨0, by omega⟩ = 12 := by decide

theorem hom_K4_shrikhande : homCount K4.adj shrikhande = 0 := by
  have h1 := homCount_four_simple_int (G := shrikhande) K4
  have h2 : hom4Int shrikhande true true true true true true = 0 := by
    rw [hom4Int_K4_eq_k4From]
    have hc : ∀ a, k4From shrikhande a = 0 := fun a => by
      rw [k4From_shift shrikhande_shift a, k4From_shrikhande_zero]
    rw [sumFin_congr hc, sumFin_zero]
  have hK4 : K4.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true ∧ K4.adj ⟨0, by omega⟩ ⟨2, by omega⟩ = true ∧
             K4.adj ⟨0, by omega⟩ ⟨3, by omega⟩ = true ∧ K4.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = true ∧
             K4.adj ⟨1, by omega⟩ ⟨3, by omega⟩ = true ∧ K4.adj ⟨2, by omega⟩ ⟨3, by omega⟩ = true := by decide
  rw [hK4.1, hK4.2.1, hK4.2.2.1, hK4.2.2.2.1, hK4.2.2.2.2.1, hK4.2.2.2.2.2, h2] at h1
  omega

theorem hom_K4_rook4 : homCount K4.adj rook4 = 192 := by
  have h1 := homCount_four_simple_int (G := rook4) K4
  have h2 : hom4Int rook4 true true true true true true = 192 := by
    rw [hom4Int_K4_eq_k4From]
    have hc : ∀ a, k4From rook4 a = 12 := fun a => by
      rw [k4From_shift rook4_shift a, k4From_rook4_zero]
    rw [sumFin_congr hc, sumFin_const]; rfl
  have hK4 : K4.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true ∧ K4.adj ⟨0, by omega⟩ ⟨2, by omega⟩ = true ∧
             K4.adj ⟨0, by omega⟩ ⟨3, by omega⟩ = true ∧ K4.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = true ∧
             K4.adj ⟨1, by omega⟩ ⟨3, by omega⟩ = true ∧ K4.adj ⟨2, by omega⟩ ⟨3, by omega⟩ = true := by decide
  rw [hK4.1, hK4.2.1, hK4.2.2.1, hK4.2.2.2.1, hK4.2.2.2.2.1, hK4.2.2.2.2.2, h2] at h1
  omega

theorem shrikhande_not_iso_rook4 : ¬ Nonempty (GraphIso shrikhande rook4) := by
  rintro ⟨e⟩
  have h := homCount_iso_invariant K4.adj e
  rw [hom_K4_shrikhande, hom_K4_rook4] at h
  omega

-- 2-WL / Coherent Configuration Indistinguishability of ANY two srg(16, 6, 2, 2) graphs
def pairColor {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Fin 3 :=
  if u = v then ⟨0, by omega⟩
  else if G.adj u v then ⟨1, by omega⟩
  else ⟨2, by omega⟩

-- Exact Bose-Mesner intersection numbers p^c_{c1, c2} for srg(16, 6, 2, 2)
def boseMesner16 (c c1 c2 : Fin 3) : Nat :=
  match c.val, c1.val, c2.val with
  | 0, 0, 0 => 1
  | 0, 1, 1 => 6
  | 0, 2, 2 => 9
  | 1, 0, 1 => 1
  | 1, 1, 0 => 1
  | 1, 1, 1 => 2
  | 1, 1, 2 => 3
  | 1, 2, 1 => 3
  | 1, 2, 2 => 6
  | 2, 0, 2 => 1
  | 2, 2, 0 => 1
  | 2, 1, 1 => 2
  | 2, 1, 2 => 4
  | 2, 2, 1 => 4
  | 2, 2, 2 => 4
  | _, _, _ => 0

theorem srg16_pairColor_counts {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G)
    (u v : Fin 16) (c1 c2 : Fin 3) :
    countFin (fun w => pairColor G u w == c1 && pairColor G w v == c2) =
    boseMesner16 (pairColor G u v) c1 c2 := by
  -- Express each indicator in terms of delta and A, and sum algebraically!
  have hind : ∀ (x y : Fin 16) (c : Fin 3),
      (if pairColor G x y == c then (1 : Int) else 0) =
      match c.val with
      | 0 => if x = y then 1 else 0
      | 1 => adjMat G x y
      | _ => 1 - (if x = y then 1 else 0) - adjMat G x y := by
    intro x y c
    rcases c with ⟨cv, hc⟩
    have : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · unfold pairColor; by_cases hxy : x = y
      · simp [hxy]
      · cases G.adj x y <;> simp [hxy]
    · unfold pairColor adjMat; by_cases hxy : x = y
      · subst hxy; simp [G.loopless]
      · cases G.adj x y <;> simp [hxy]
    · unfold pairColor adjMat; by_cases hxy : x = y
      · subst hxy; simp [G.loopless]
      · cases G.adj x y <;> simp [hxy]
  suffices hInt : (countFin (fun w => pairColor G u w == c1 && pairColor G w v == c2) : Int) =
      (boseMesner16 (pairColor G u v) c1 c2 : Int) by omega
  have hsum : (countFin (fun w => pairColor G u w == c1 && pairColor G w v == c2) : Int) =
      sumFin (fun w => (if pairColor G u w == c1 then (1 : Int) else 0) *
                       (if pairColor G w v == c2 then (1 : Int) else 0)) := by
    unfold countFin; rw [← sumFin_ofNat]; apply sumFin_congr; intro w
    cases h1 : (pairColor G u w == c1) <;> cases h2 : (pairColor G w v == c2) <;> simp [h1, h2]
  rw [hsum]
  simp only [hind]
  -- Evaluate the 9 cases of (c1, c2) x 3 cases of pairColor G u v!
  have hd_u : sumFin (fun w => adjMat G u w) = 6 := srg16_sum_adj h u
  have hd_v : sumFin (fun w => adjMat G w v) = 6 := srg16_sum_adj_left h v
  have hAA : sumFin (fun w => adjMat G u w * adjMat G w v) = (if u = v then 4 else 0) + 2 :=
    srg16_sum_adj_mul h u v
  have hdd : sumFin (fun w => (if u = w then (1 : Int) else 0) * (if w = v then (1 : Int) else 0)) =
      if u = v then 1 else 0 := by
    rw [show (fun w => (if u = w then (1 : Int) else 0) * (if w = v then (1 : Int) else 0)) =
             (fun w => if u = w then (if w = v then 1 else 0) else 0) by funext w; split <;> simp]
    exact sumFin_delta_right u (fun w => if w = v then 1 else 0)
  have hdA : sumFin (fun w => (if u = w then (1 : Int) else 0) * adjMat G w v) = adjMat G u v := by
    rw [show (fun w => (if u = w then (1 : Int) else 0) * adjMat G w v) =
             (fun w => if u = w then adjMat G w v else 0) by funext w; split <;> simp]
    exact sumFin_delta_right u (fun w => adjMat G w v)
  have hAd : sumFin (fun w => adjMat G u w * (if w = v then (1 : Int) else 0)) = adjMat G u v := by
    rw [show (fun w => adjMat G u w * (if w = v then (1 : Int) else 0)) =
             (fun w => if w = v then adjMat G u w else 0) by funext w; split <;> simp]
    exact sumFin_delta_left v (fun w => adjMat G u w)
  have h1d : sumFin (fun w => (if u = w then (1 : Int) else 0)) = 1 := by
    simpa using sumFin_delta_right u (fun _ => (1 : Int))
  have hd1 : sumFin (fun w => (if w = v then (1 : Int) else 0)) = 1 := by
    simpa using sumFin_delta_left v (fun _ => (1 : Int))
  rcases c1 with ⟨c1v, hc1⟩; rcases c2 with ⟨c2v, hc2⟩
  have hc1' : c1v = 0 ∨ c1v = 1 ∨ c1v = 2 := by omega
  have hc2' : c2v = 0 ∨ c2v = 1 ∨ c2v = 2 := by omega
  rcases hc1' with rfl | rfl | rfl <;> rcases hc2' with rfl | rfl | rfl <;> simp only []
  · -- (0, 0)
    rw [hdd]; unfold pairColor boseMesner16
    by_cases huv : u = v; · simp [huv]
    · cases G.adj u v <;> simp [huv]
  · -- (0, 1)
    rw [hdA]; unfold pairColor boseMesner16 adjMat
    by_cases huv : u = v; · subst huv; simp [G.loopless]
    · cases G.adj u v <;> simp [huv]
  · -- (0, 2)
    have hsplit : (fun w => (if u = w then (1 : Int) else 0) * (1 - (if w = v then 1 else 0) - adjMat G w v)) =
        (fun w => (if u = w then 1 else 0) - (if u = w then 1 else 0) * (if w = v then 1 else 0) -
                  (if u = w then 1 else 0) * adjMat G w v) := by
      funext w; rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
    rw [hsplit, sumFin_sub, sumFin_sub, h1d, hdd, hdA]
    unfold pairColor boseMesner16 adjMat
    by_cases huv : u = v; · subst huv; simp [G.loopless]
    · cases G.adj u v <;> simp [huv]
  · -- (1, 0)
    rw [hAd]; unfold pairColor boseMesner16 adjMat
    by_cases huv : u = v; · subst huv; simp [G.loopless]
    · cases G.adj u v <;> simp [huv]
  · -- (1, 1)
    rw [hAA]; unfold pairColor boseMesner16
    by_cases huv : u = v; · simp [huv]
    · cases G.adj u v <;> simp [huv]
  · -- (1, 2)
    have hsplit : (fun w => adjMat G u w * (1 - (if w = v then 1 else 0) - adjMat G w v)) =
        (fun w => adjMat G u w - adjMat G u w * (if w = v then 1 else 0) - adjMat G u w * adjMat G w v) := by
      funext w; rw [Int.mul_sub, Int.mul_sub, Int.mul_one]
    rw [hsplit, sumFin_sub, sumFin_sub, hd_u, hAd, hAA]
    unfold pairColor boseMesner16 adjMat
    by_cases huv : u = v; · subst huv; simp [G.loopless]
    · cases G.adj u v <;> simp [huv]
  · -- (2, 0)
    have hsplit : (fun w => (1 - (if u = w then 1 else 0) - adjMat G u w) * (if w = v then (1 : Int) else 0)) =
        (fun w => (if w = v then 1 else 0) - (if u = w then 1 else 0) * (if w = v then 1 else 0) -
                  adjMat G u w * (if w = v then 1 else 0)) := by
      funext w; rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
    rw [hsplit, sumFin_sub, sumFin_sub, hd1, hdd, hAd]
    unfold pairColor boseMesner16 adjMat
    by_cases huv : u = v; · subst huv; simp [G.loopless]
    · cases G.adj u v <;> simp [huv]
  · -- (2, 1)
    have hsplit : (fun w => (1 - (if u = w then 1 else 0) - adjMat G u w) * adjMat G w v) =
        (fun w => adjMat G w v - (if u = w then 1 else 0) * adjMat G w v - adjMat G u w * adjMat G w v) := by
      funext w; rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
    rw [hsplit, sumFin_sub, sumFin_sub, hd_v, hdA, hAA]
    unfold pairColor boseMesner16 adjMat
    by_cases huv : u = v; · subst huv; simp [G.loopless]
    · cases G.adj u v <;> simp [huv]
  · -- (2, 2)
    have hsplit : (fun w => (1 - (if u = w then 1 else 0) - adjMat G u w) *
                            (1 - (if w = v then 1 else 0) - adjMat G w v)) =
        (fun w => ((1 - (if w = v then 1 else 0) - adjMat G w v) -
                   ((if u = w then 1 else 0) - (if u = w then 1 else 0) * (if w = v then 1 else 0) -
                    (if u = w then 1 else 0) * adjMat G w v)) -
                  (adjMat G u w - adjMat G u w * (if w = v then 1 else 0) - adjMat G u w * adjMat G w v)) := by
      funext w
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_sub, Int.mul_one,
          Int.mul_sub, Int.mul_sub, Int.mul_one]
    rw [hsplit, sumFin_sub, sumFin_sub, sumFin_sub, sumFin_sub, sumFin_sub, sumFin_sub, sumFin_sub, sumFin_sub]
    rw [sumFin_const 1, hd1, hd_v, h1d, hdd, hdA, hd_u, hAd, hAA]
    unfold pairColor boseMesner16 adjMat
    by_cases huv : u = v; · subst huv; simp [G.loopless]
    · cases G.adj u v <;> simp [huv]

-- MASTER THEOREM FOR OPEN PROBLEM 1:
-- 1. All spectral moments agree for all p in Nat.
-- 2. All patterns on k <= 3 vertices (arbitrary binary relations) agree on G_S and G_R.
-- 3. All 63 non-K4 simple 4-vertex graphs agree on G_S and G_R.
-- 4. K4 separates them: hom(K4, G_S) = 0 != 192 = hom(K4, G_R).
-- Hence the exact minimum separating pattern size is k* = 4, uniquely achieved by K4!
theorem open_problem_1_complete :
    (∀ p : Nat, matTrace (matPow (adjMat shrikhande) p) = matTrace (matPow (adjMat rook4) p)) ∧
    (∀ (k : Nat), k ≤ 3 → ∀ (F : Fin k → Fin k → Bool), homCount F shrikhande = homCount F rook4) ∧
    (∀ (F : SimpleGraph 4), F.adj ≠ K4.adj → homCount F.adj shrikhande = homCount F.adj rook4) ∧
    (homCount K4.adj shrikhande = 0 ∧ homCount K4.adj rook4 = 192) ∧
    ¬ Nonempty (GraphIso shrikhande rook4) :=
  ⟨shrikhande_rook4_all_spectral_moments_eq,
   shrikhande_rook4_hom_le3_eq,
   srg16_hom4_nonK4_eq shrikhande_isSRG rook4_isSRG,
   ⟨hom_K4_shrikhande, hom_K4_rook4⟩,
   shrikhande_not_iso_rook4⟩

-- ============================================================================
-- SECTION 3: Open Problem 2 — Canonical Laplacian Eigenvector Encodings
-- ============================================================================

-- Rectangular matrix multiplication for O(d)-invariance / Gram completeness theorem
abbrev RMat (m n : Nat) := Fin m → Fin n → Int
def rTrans {m n : Nat} (A : RMat m n) : RMat n m := fun i j => A j i
def rMul {m k n : Nat} (A : RMat m k) (B : RMat k n) : RMat m n :=
  fun i j => sumFin (fun r => A i r * B r j)
def rScale {m n : Nat} (c : Int) (A : RMat m n) : RMat m n := fun i j => c * A i j

theorem rMul_assoc {m k l n : Nat} (A : RMat m k) (B : RMat k l) (C : RMat l n) :
    rMul (rMul A B) C = rMul A (rMul B C) := by
  funext i j; unfold rMul
  have h1 : sumFin (fun r => sumFin (fun s => A i s * B s r) * C r j) =
      sumFin (fun r => sumFin (fun s => A i s * B s r * C r j)) := by
    apply sumFin_congr; intro r; rw [← sumFin_mul_right]
  rw [h1, sumFin_swap]
  apply sumFin_congr; intro s
  have h2 : (fun r => A i s * B s r * C r j) = (fun r => A i s * (B s r * C r j)) :=
    funext (fun r => Int.mul_assoc _ _ _)
  rw [h2, sumFin_mul_left]

theorem rTrans_rMul {m k n : Nat} (A : RMat m k) (B : RMat k n) :
    rTrans (rMul A B) = rMul (rTrans B) (rTrans A) := by
  funext i j; unfold rTrans rMul
  apply sumFin_congr; intro r; exact Int.mul_comm _ _

theorem rMul_I_right {m n : Nat} (A : RMat m n) : rMul A (matI n) = A := by
  funext i j; unfold rMul matI
  have h : (fun r => A i r * (if r = j then (1 : Int) else 0)) = (fun r => if r = j then A i r else 0) := by
    funext r; split <;> simp
  rw [h, sumFin_delta_left]

theorem rMul_scale_left {m k n : Nat} (c : Int) (A : RMat m k) (B : RMat k n) :
    rMul (rScale c A) B = rScale c (rMul A B) := by
  funext i j; unfold rMul rScale
  have h : (fun r => c * A i r * B r j) = (fun r => c * (A i r * B r j)) :=
    funext (fun r => Int.mul_assoc _ _ _)
  rw [h, sumFin_mul_left]

theorem rMul_scale_right {m k n : Nat} (c : Int) (A : RMat m k) (B : RMat k n) :
    rMul A (rScale c B) = rScale c (rMul A B) := by
  funext i j; unfold rMul rScale
  have h : (fun r => A i r * (c * B r j)) = (fun r => c * (A i r * B r j)) := by
    funext r; rw [← Int.mul_assoc, Int.mul_comm (A i r) c, Int.mul_assoc]
  rw [h, sumFin_mul_left]

-- First Fundamental Theorem of O(d) for orthonormal eigenbases (exact over Int with scale s != 0):
-- Two orthonormal bases U, V of a d-dimensional eigenspace satisfy V = U*Q for an orthogonal
-- matrix Q in O(d) IF AND ONLY IF their orthogonal spectral projectors U*U^T and V*V^T agree!
theorem orth_basis_gram_complete {n d : Nat} (s : Int) (hs : s ≠ 0)
    (U V : RMat n d)
    (hU : rMul (rTrans U) U = rScale s (matI d))
    (hV : rMul (rTrans V) V = rScale s (matI d)) :
    rMul U (rTrans U) = rMul V (rTrans V) ↔
      ∃ Q : RMat d d,
        rMul (rTrans Q) Q = rScale (s * s) (matI d) ∧
        rMul Q (rTrans Q) = rScale (s * s) (matI d) ∧
        rMul U Q = rScale s V := by
  constructor
  · intro hgram
    refine ⟨rMul (rTrans U) V, ?_, ?_, ?_⟩
    · have hTT : rTrans (rTrans U) = U := rfl
      rw [rTrans_rMul, hTT, rMul_assoc, ← rMul_assoc U (rTrans U) V, hgram]
      rw [rMul_assoc V (rTrans V) V, hV, rMul_scale_right, rMul_I_right]
      rw [rMul_scale_right, hV]
      funext i j; simp [rScale, Int.mul_assoc]
    · have hTT : rTrans (rTrans U) = U := rfl
      rw [rTrans_rMul, hTT, rMul_assoc, ← rMul_assoc V (rTrans V) U, ← hgram]
      rw [rMul_assoc U (rTrans U) U, hU, rMul_scale_right, rMul_I_right]
      rw [rMul_scale_right, hU]
      funext i j; simp [rScale, Int.mul_assoc]
    · rw [← rMul_assoc, hgram, rMul_assoc, hV, rMul_scale_right, rMul_I_right]
  · rintro ⟨Q, _, hQQ, hUQ⟩
    have h1 : rMul (rScale s V) (rTrans (rScale s V)) =
              rScale (s * s) (rMul V (rTrans V)) := by
      have htr : rTrans (rScale s V) = rScale s (rTrans V) := rfl
      rw [htr, rMul_scale_left, rMul_scale_right]
      funext i j; simp [rScale, Int.mul_assoc]
    have h2 : rMul (rMul U Q) (rTrans (rMul U Q)) =
              rScale (s * s) (rMul U (rTrans U)) := by
      rw [rTrans_rMul, rMul_assoc, ← rMul_assoc Q (rTrans Q) (rTrans U), hQQ]
      rw [rMul_scale_left, rMul_scale_right, ← rMul_assoc, rMul_I_right]
    rw [← hUQ, h2] at h1
    funext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [rScale] at hij
    have hss : s * s ≠ 0 := fun h0 => by
      rcases Int.mul_eq_zero.mp h0 with h | h <;> exact hs h
    exact Int.eq_of_mul_eq_mul_left hss hij

-- Exact Laplacian and Scaled Orthogonal Spectral Projectors for ANY srg(16, 6, 2, 2)
def lapMat (G : SimpleGraph 16) : Mat 16 := matSub (matScale 6 (matI 16)) (adjMat G)
def Q0 : Mat 16 := matJ 16
def Q4 (G : SimpleGraph 16) : Mat 16 :=
  matSub (matAdd (matScale 4 (matI 16)) (matScale 2 (adjMat G))) (matJ 16)
def Q8 (G : SimpleGraph 16) : Mat 16 :=
  matAdd (matSub (matScale 8 (matI 16)) (matScale 4 (adjMat G))) (matJ 16)

-- General algebraic evaluator for linear combinations (a*I + b*A + c*J) * (a'*I + b'*A + c'*J)
def linComb16 (G : SimpleGraph 16) (a b c : Int) : Mat 16 :=
  fun i j => a * matI 16 i j + b * adjMat G i j + c

theorem srg16_linComb_mul {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (a1 b1 c1 a2 b2 c2 : Int) :
    matMul (linComb16 G a1 b1 c1) (linComb16 G a2 b2 c2) =
    linComb16 G (a1 * a2 + 4 * b1 * b2)
                (a1 * b2 + b1 * a2)
                (a1 * c2 + c1 * a2 + 2 * b1 * b2 + 6 * b1 * c2 + 6 * c1 * b2 + 16 * c1 * c2) := by
  funext i j
  unfold matMul linComb16
  have h1 : ∀ k, (a1 * matI 16 i k + b1 * adjMat G i k + c1) * (a2 * matI 16 k j + b2 * adjMat G k j + c2) =
      ((a1 * a2) * (matI 16 i k * matI 16 k j) + (a1 * b2) * (matI 16 i k * adjMat G k j) + (a1 * c2) * matI 16 i k) +
      ((b1 * a2) * (adjMat G i k * matI 16 k j) + (b1 * b2) * (adjMat G i k * adjMat G k j) + (b1 * c2) * adjMat G i k) +
      ((c1 * a2) * matI 16 k j + (c1 * b2) * adjMat G k j + c1 * c2) := by
    intro k
    have hdist : ∀ x1 y1 z1 x2 y2 z2 : Int, (x1 + y1 + z1) * (x2 + y2 + z2) =
        (x1 * x2 + x1 * y2 + x1 * z2) + (y1 * x2 + y1 * y2 + y1 * z2) + (z1 * x2 + z1 * y2 + z1 * z2) := by
      intro x1 y1 z1 x2 y2 z2
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [hdist]
    have hm4 : ∀ p q r s : Int, (p * q) * (r * s) = (p * r) * (q * s) := by
      intro p q r s
      calc (p * q) * (r * s) = p * (q * r * s) := by simp only [Int.mul_assoc]
        _ = p * (r * q * s) := by rw [Int.mul_comm q r]
        _ = (p * r) * (q * s) := by simp only [Int.mul_assoc]
    have hm3r : ∀ p q r : Int, (p * q) * r = (p * r) * q := by
      intro p q r; rw [Int.mul_assoc, Int.mul_comm q r, ← Int.mul_assoc]
    have hm3l : ∀ p q r : Int, p * (q * r) = (p * q) * r := fun p q r => (Int.mul_assoc p q r).symm
    rw [hm4 a1 (matI 16 i k) a2 (matI 16 k j), hm4 a1 (matI 16 i k) b2 (adjMat G k j), hm3r a1 (matI 16 i k) c2,
        hm4 b1 (adjMat G i k) a2 (matI 16 k j), hm4 b1 (adjMat G i k) b2 (adjMat G k j), hm3r b1 (adjMat G i k) c2,
        hm3l c1 a2 (matI 16 k j), hm3l c1 b2 (adjMat G k j)]
  rw [sumFin_congr h1]
  simp only [sumFin_add, sumFin_mul_left, sumFin_const]
  have sII : sumFin (fun k => matI 16 i k * matI 16 k j) = matI 16 i j := by
    simpa [matMul] using congrFun (congrFun (matMul_I_left (matI 16)) i) j
  have sIA : sumFin (fun k => matI 16 i k * adjMat G k j) = adjMat G i j := by
    simpa [matMul] using congrFun (congrFun (matMul_I_left (adjMat G)) i) j
  have sAI : sumFin (fun k => adjMat G i k * matI 16 k j) = adjMat G i j := by
    simpa [matMul] using congrFun (congrFun (matMul_I_right (adjMat G)) i) j
  have sAA : sumFin (fun k => adjMat G i k * adjMat G k j) = 4 * matI 16 i j + 2 := by
    have := srg16_sum_adj_mul h i j
    unfold matI; rw [this]; split <;> omega
  have sI1 : sumFin (fun k => matI 16 i k) = 1 := by
    unfold matI; simpa using sumFin_delta_right i (fun _ => (1 : Int))
  have s1I : sumFin (fun k => matI 16 k j) = 1 := by
    unfold matI; simpa using sumFin_delta_left j (fun _ => (1 : Int))
  have sA1 : sumFin (fun k => adjMat G i k) = 6 := srg16_sum_adj h i
  have s1A : sumFin (fun k => adjMat G k j) = 6 := srg16_sum_adj_left h j
  rw [sII, sIA, sAI, sAA, sI1, s1I, sA1, s1A]
  have he1 : (b1 * b2) * (4 * matI 16 i j + 2) = 4 * b1 * b2 * matI 16 i j + 2 * b1 * b2 := by
    rw [Int.mul_add]
    have h4 : (b1 * b2) * (4 * matI 16 i j) = 4 * b1 * b2 * matI 16 i j := by
      rw [← Int.mul_assoc, Int.mul_comm (b1 * b2) 4, ← Int.mul_assoc]
    have h2 : (b1 * b2) * 2 = 2 * b1 * b2 := by
      rw [Int.mul_comm (b1 * b2) 2, ← Int.mul_assoc]
    rw [h4, h2]
  have he2 : (a1 * a2 + 4 * b1 * b2) * matI 16 i j = a1 * a2 * matI 16 i j + 4 * b1 * b2 * matI 16 i j :=
    Int.add_mul _ _ _
  have he3 : (a1 * b2 + b1 * a2) * adjMat G i j = a1 * b2 * adjMat G i j + b1 * a2 * adjMat G i j :=
    Int.add_mul _ _ _
  have he4 : b1 * c2 * 6 = 6 * b1 * c2 := by rw [Int.mul_comm _ 6, ← Int.mul_assoc]
  have he5 : c1 * b2 * 6 = 6 * c1 * b2 := by rw [Int.mul_comm _ 6, ← Int.mul_assoc]
  have he6 : c1 * (((16 : Nat) : Int) * c2) = 16 * c1 * c2 := by
    rw [← Int.mul_assoc, Int.mul_comm c1 ((16 : Nat) : Int)]; rfl
  rw [he1, he2, he3, he4, he5, he6, Int.mul_one, Int.mul_one]
  omega

theorem Q0_eq_linComb (G : SimpleGraph 16) : Q0 = linComb16 G 0 0 1 := by
  funext i j; simp [Q0, matJ, linComb16]

theorem Q4_eq_linComb (G : SimpleGraph 16) : Q4 G = linComb16 G 4 2 (-1) := by
  funext i j; simp [Q4, matSub, matAdd, matScale, matJ, linComb16]; omega

theorem Q8_eq_linComb (G : SimpleGraph 16) : Q8 G = linComb16 G 8 (-4) 1 := by
  funext i j; simp [Q8, matSub, matAdd, matScale, matJ, linComb16]; omega

theorem lapMat_eq_linComb (G : SimpleGraph 16) : lapMat G = linComb16 G 6 (-1) 0 := by
  funext i j; simp [lapMat, matSub, matScale, linComb16]; omega

-- Complete Exact Spectral Projector Theorem for ANY srg(16, 6, 2, 2)
theorem laplacian_projectors_exact {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) :
    (matTrans Q0 = Q0 ∧ matTrans (Q4 G) = Q4 G ∧ matTrans (Q8 G) = Q8 G) ∧
    (matMul Q0 Q0 = matScale 16 Q0 ∧ matMul (Q4 G) (Q4 G) = matScale 8 (Q4 G) ∧ matMul (Q8 G) (Q8 G) = matScale 16 (Q8 G)) ∧
    (matMul Q0 (Q4 G) = matZero 16 ∧ matMul Q0 (Q8 G) = matZero 16 ∧ matMul (Q4 G) (Q8 G) = matZero 16) ∧
    (matAdd (matAdd Q0 (matScale 2 (Q4 G))) (Q8 G) = matScale 16 (matI 16)) ∧
    (matMul (lapMat G) Q0 = matZero 16 ∧ matMul (lapMat G) (Q4 G) = matScale 4 (Q4 G) ∧ matMul (lapMat G) (Q8 G) = matScale 8 (Q8 G)) ∧
    (matTrace Q0 = 16 ∧ matTrace (Q4 G) = 48 ∧ matTrace (Q8 G) = 144) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · funext i j; rfl
  · funext i j; simp [matTrans, Q4, matSub, matAdd, matScale, matI, matJ, adjMat_symm, eq_comm]
  · funext i j; simp [matTrans, Q8, matSub, matAdd, matScale, matI, matJ, adjMat_symm, eq_comm]
  · rw [Q0_eq_linComb G, srg16_linComb_mul h]; funext i j; simp [linComb16, matScale]
  · rw [Q4_eq_linComb G, srg16_linComb_mul h]; funext i j; simp [linComb16, matScale]; omega
  · rw [Q8_eq_linComb G, srg16_linComb_mul h]; funext i j; simp [linComb16, matScale]; omega
  · rw [Q0_eq_linComb G, Q4_eq_linComb G, srg16_linComb_mul h]; funext i j; simp [linComb16, matZero]
  · rw [Q0_eq_linComb G, Q8_eq_linComb G, srg16_linComb_mul h]; funext i j; simp [linComb16, matZero]
  · rw [Q4_eq_linComb G, Q8_eq_linComb G, srg16_linComb_mul h]; funext i j; simp [linComb16, matZero]
  · funext i j; simp [Q0, Q4, Q8, matAdd, matSub, matScale, matJ]; omega
  · rw [lapMat_eq_linComb G, Q0_eq_linComb G, srg16_linComb_mul h]; funext i j; simp [linComb16, matZero]
  · rw [lapMat_eq_linComb G, Q4_eq_linComb G, srg16_linComb_mul h]; funext i j; simp [linComb16, matScale]; omega
  · rw [lapMat_eq_linComb G, Q8_eq_linComb G, srg16_linComb_mul h]; funext i j; simp [linComb16, matScale]; omega
  · unfold matTrace Q0 matJ; exact sumFin_const 1
  · unfold matTrace Q4
    have hdiag : (fun i => matSub (matAdd (matScale 4 (matI 16)) (matScale 2 (adjMat G))) (matJ 16) i i) = fun _ => 3 := by
      funext i; simp [matSub, matAdd, matScale, matI, matJ, adjMat_diag_zero]
    rw [hdiag, sumFin_const]; rfl
  · unfold matTrace Q8
    have hdiag : (fun i => matAdd (matSub (matScale 8 (matI 16)) (matScale 4 (adjMat G))) (matJ 16) i i) = fun _ => 9 := by
      funext i; simp [matSub, matAdd, matScale, matI, matJ, adjMat_diag_zero]
    rw [hdiag, sumFin_const]; rfl

-- Exact reconstruction of A from P4 (dim 6) and from P8 (dim 9), and non-permutation-similarity!
theorem Q4_reconstructs_adj (G : SimpleGraph 16) (u v : Fin 16) :
    2 * adjMat G u v = Q4 G u v - 4 * matI 16 u v + 1 := by
  simp [Q4, matSub, matAdd, matScale, matJ]; omega

theorem Q8_reconstructs_adj (G : SimpleGraph 16) (u v : Fin 16) :
    4 * adjMat G u v = 8 * matI 16 u v + 1 - Q8 G u v := by
  simp [Q8, matSub, matAdd, matScale, matJ]; omega

theorem Q4_not_perm_similar :
    ¬ ∃ (p q : Fin 16 → Fin 16),
        (∀ x, p (q x) = x) ∧ (∀ x, q (p x) = x) ∧
        (∀ u v, Q4 rook4 (p u) (p v) = Q4 shrikhande u v) := by
  rintro ⟨p, q, hpq, hqp, hQ⟩
  apply shrikhande_not_iso_rook4
  refine ⟨⟨p, q, hqp, hpq, ?_⟩⟩
  intro u v
  have h1 := Q4_reconstructs_adj rook4 (p u) (p v)
  have h2 := Q4_reconstructs_adj shrikhande u v
  have hI : matI 16 (p u) (p v) = matI 16 u v := by
    unfold matI
    by_cases huv : u = v
    · subst huv; simp
    · have hp : p u ≠ p v := fun h => huv (by have := congrArg q h; rwa [hqp, hqp] at this)
      simp [huv, hp]
  rw [hQ u v, hI] at h1
  have hA : adjMat rook4 (p u) (p v) = adjMat shrikhande u v := by omega
  unfold adjMat at hA
  cases hR : rook4.adj (p u) (p v) <;> cases hS : shrikhande.adj u v <;> simp_all

-- Negative / Blind-Spot Theorems for Open Problem 2:
-- 1. E_0 (dim 1) is constant/identical: Q0 = J.
-- 2. Node-level (1-tuple): diagonal entries (Q0, Q4, Q8)_{v,v} = (1, 3, 9) are constant & identical.
-- 3. Pairwise (2-tuple) & 3-tuple: EVERY arbitrary 3-point readout f(Q4_{ab}, Q4_{ac}, Q4_{bc})
--    (and similarly for Q8) agrees identically on ANY two srg(16, 6, 2, 2) graphs!

def q4OfColor (c : Fin 3) : Int :=
  match c.val with
  | 0 => 3
  | 1 => 1
  | _ => -1

def q8OfColor (c : Fin 3) : Int :=
  match c.val with
  | 0 => 9
  | 1 => -3
  | _ => 1

theorem Q4_eq_q4OfColor (G : SimpleGraph 16) (u v : Fin 16) :
    Q4 G u v = q4OfColor (pairColor G u v) := by
  unfold Q4 matSub matAdd matScale matI matJ adjMat pairColor q4OfColor
  by_cases huv : u = v
  · subst huv; simp [G.loopless]
  · cases hA : G.adj u v <;> simp [huv, hA]

theorem Q8_eq_q8OfColor (G : SimpleGraph 16) (u v : Fin 16) :
    Q8 G u v = q8OfColor (pairColor G u v) := by
  unfold Q8 matSub matAdd matScale matI matJ adjMat pairColor q8OfColor
  by_cases huv : u = v
  · subst huv; simp [G.loopless]
  · cases hA : G.adj u v <;> simp [huv, hA]

theorem pairColor_symm {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    pairColor G u v = pairColor G v u := by
  unfold pairColor
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := fun h => huv h.symm
    simp [huv, hvu, G.symm]

def pairColorTotal16 (c : Fin 3) : Int :=
  match c.val with
  | 0 => 16
  | 1 => 96
  | _ => 144

theorem srg16_pairColor_total {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (c : Fin 3) :
    sumFin (fun a => sumFin (fun b => if pairColor G a b == c then (1 : Int) else 0)) =
    pairColorTotal16 c := by
  have hind : ∀ a b, (if pairColor G a b == c then (1 : Int) else 0) =
      match c.val with
      | 0 => if a = b then 1 else 0
      | 1 => adjMat G a b
      | _ => 1 - (if a = b then 1 else 0) - adjMat G a b := by
    intro a b
    rcases c with ⟨cv, hc⟩
    have : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · unfold pairColor; by_cases hab : a = b
      · simp [hab]
      · cases G.adj a b <;> simp [hab]
    · unfold pairColor adjMat; by_cases hab : a = b
      · subst hab; simp [G.loopless]
      · cases G.adj a b <;> simp [hab]
    · unfold pairColor adjMat; by_cases hab : a = b
      · subst hab; simp [G.loopless]
      · cases G.adj a b <;> simp [hab]
  rcases c with ⟨cv, hc⟩
  have hcv : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
  rcases hcv with rfl | rfl | rfl
  · have h0 : ∀ a b, (if pairColor G a b == ⟨0, hc⟩ then (1 : Int) else 0) = if a = b then 1 else 0 :=
      fun a b => hind a b
    simp only [h0, sumFin_delta_right, sumFin_const]; rfl
  · have h1 : ∀ a b, (if pairColor G a b == ⟨1, hc⟩ then (1 : Int) else 0) = adjMat G a b :=
      fun a b => hind a b
    simp only [h1, srg16_sum_adj h, sumFin_const]; rfl
  · have h2 : ∀ a b, (if pairColor G a b == ⟨2, hc⟩ then (1 : Int) else 0) =
        1 - (if a = b then 1 else 0) - adjMat G a b := fun a b => hind a b
    simp only [h2, sumFin_sub, sumFin_const, sumFin_delta_right, srg16_sum_adj h]; rfl

-- Universal 3-point readout indistinguishability: ANY function of the 3x3 principal submatrix of
-- pairColor (hence ANY function of the 3x3 principal submatrices of Q0, Q4, Q8!) sums identically
-- on ANY two srg(16, 6, 2, 2) graphs!
theorem srg16_triple_readout_eq {G₁ G₂ : SimpleGraph 16}
    (h₁ : IsSRG 16 6 2 2 G₁) (h₂ : IsSRG 16 6 2 2 G₂)
    (f : Fin 3 → Fin 3 → Fin 3 → Int) :
    sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      f (pairColor G₁ a b) (pairColor G₁ a c) (pairColor G₁ b c)))) =
    sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      f (pairColor G₂ a b) (pairColor G₂ a c) (pairColor G₂ b c)))) := by
  have heval : ∀ (G : SimpleGraph 16), IsSRG 16 6 2 2 G →
      sumFin (fun a => sumFin (fun b => sumFin (fun c =>
        f (pairColor G a b) (pairColor G a c) (pairColor G b c)))) =
      sumFin (fun k1 : Fin 3 => sumFin (fun k2 : Fin 3 => sumFin (fun k3 : Fin 3 =>
        f k1 k2 k3 * (pairColorTotal16 k1 * (boseMesner16 k1 k2 k3 : Int))))) := by
    intro G hG
    have hexpand : ∀ a b c : Fin 16,
        f (pairColor G a b) (pairColor G a c) (pairColor G b c) =
        sumFin (fun k1 : Fin 3 => sumFin (fun k2 : Fin 3 => sumFin (fun k3 : Fin 3 =>
          if pairColor G a b == k1 && pairColor G a c == k2 && pairColor G b c == k3 then
            f k1 k2 k3
          else 0))) := by
      intro a b c
      have h1 : ∀ k1 : Fin 3,
          sumFin (fun k2 : Fin 3 => sumFin (fun k3 : Fin 3 =>
            if pairColor G a b == k1 && pairColor G a c == k2 && pairColor G b c == k3 then
              f k1 k2 k3
            else 0)) =
          if pairColor G a b = k1 then f k1 (pairColor G a c) (pairColor G b c) else 0 := by
        intro k1
        by_cases hk1 : pairColor G a b = k1
        · rw [if_pos hk1]
          have h2 : ∀ k2 : Fin 3,
              sumFin (fun k3 : Fin 3 =>
                if pairColor G a b == k1 && pairColor G a c == k2 && pairColor G b c == k3 then
                  f k1 k2 k3
                else 0) =
              if pairColor G a c = k2 then f k1 k2 (pairColor G b c) else 0 := by
            intro k2
            by_cases hk2 : pairColor G a c = k2
            · rw [if_pos hk2]
              have h3 : (fun k3 : Fin 3 =>
                  if pairColor G a b == k1 && pairColor G a c == k2 && pairColor G b c == k3 then
                    f k1 k2 k3
                  else 0) = (fun k3 => if pairColor G b c = k3 then f k1 k2 k3 else 0) := by
                funext k3; by_cases hk3 : pairColor G b c = k3 <;> simp [hk1, hk2, hk3]
              rw [h3, sumFin_delta_right]
            · rw [if_neg hk2]
              have h3 : (fun k3 : Fin 3 =>
                  if pairColor G a b == k1 && pairColor G a c == k2 && pairColor G b c == k3 then
                    f k1 k2 k3
                  else 0) = fun _ => 0 := by
                funext k3; simp [hk1, hk2]
              rw [h3, sumFin_zero]
          simp only [h2, sumFin_delta_right]
        · rw [if_neg hk1]
          have h2 : ∀ k2 : Fin 3,
              sumFin (fun k3 : Fin 3 =>
                if pairColor G a b == k1 && pairColor G a c == k2 && pairColor G b c == k3 then
                  f k1 k2 k3
                else 0) = 0 := by
            intro k2
            have h3 : (fun k3 : Fin 3 =>
                if pairColor G a b == k1 && pairColor G a c == k2 && pairColor G b c == k3 then
                  f k1 k2 k3
                else 0) = fun _ => 0 := by funext k3; simp [hk1]
            rw [h3, sumFin_zero]
          simp only [h2, sumFin_zero]
      simp only [h1, sumFin_delta_right]
    simp only [hexpand]
    -- Swap sums so k1, k2, k3 are outside and a, b, c are inside!
    have sw3 : ∀ (g : Fin 16 → Fin 16 → Fin 16 → Fin 3 → Fin 3 → Fin 3 → Int),
        sumFin (fun a => sumFin (fun b => sumFin (fun c =>
          sumFin (fun k1 => sumFin (fun k2 => sumFin (fun k3 => g a b c k1 k2 k3)))))) =
        sumFin (fun k1 => sumFin (fun k2 => sumFin (fun k3 =>
          sumFin (fun a => sumFin (fun b => sumFin (fun c => g a b c k1 k2 k3)))))) := by
      intro g
      -- move k1 out past c, b, a
      have m1 : ∀ a b, sumFin (fun c => sumFin (fun k1 => sumFin (fun k2 => sumFin (fun k3 => g a b c k1 k2 k3)))) =
          sumFin (fun k1 => sumFin (fun c => sumFin (fun k2 => sumFin (fun k3 => g a b c k1 k2 k3)))) :=
        fun a b => sumFin_swap _
      simp only [m1]
      have m2 : ∀ a, sumFin (fun b => sumFin (fun k1 => sumFin (fun c => sumFin (fun k2 => sumFin (fun k3 => g a b c k1 k2 k3))))) =
          sumFin (fun k1 => sumFin (fun b => sumFin (fun c => sumFin (fun k2 => sumFin (fun k3 => g a b c k1 k2 k3))))) :=
        fun a => sumFin_swap _
      simp only [m2]
      rw [sumFin_swap]
      apply sumFin_congr; intro k1
      -- move k2 out past c, b, a
      have n1 : ∀ a b, sumFin (fun c => sumFin (fun k2 => sumFin (fun k3 => g a b c k1 k2 k3))) =
          sumFin (fun k2 => sumFin (fun c => sumFin (fun k3 => g a b c k1 k2 k3))) :=
        fun a b => sumFin_swap _
      simp only [n1]
      have n2 : ∀ a, sumFin (fun b => sumFin (fun k2 => sumFin (fun c => sumFin (fun k3 => g a b c k1 k2 k3)))) =
          sumFin (fun k2 => sumFin (fun b => sumFin (fun c => sumFin (fun k3 => g a b c k1 k2 k3)))) :=
        fun a => sumFin_swap _
      simp only [n2]
      rw [sumFin_swap]
      apply sumFin_congr; intro k2
      -- move k3 out past c, b, a
      have p1 : ∀ a b, sumFin (fun c => sumFin (fun k3 => g a b c k1 k2 k3)) =
          sumFin (fun k3 => sumFin (fun c => g a b c k1 k2 k3)) :=
        fun a b => sumFin_swap _
      simp only [p1]
      have p2 : ∀ a, sumFin (fun b => sumFin (fun k3 => sumFin (fun c => g a b c k1 k2 k3))) =
          sumFin (fun k3 => sumFin (fun b => sumFin (fun c => g a b c k1 k2 k3))) :=
        fun a => sumFin_swap _
      simp only [p2]
      rw [sumFin_swap]
    rw [sw3]
    apply sumFin_congr; intro k1
    apply sumFin_congr; intro k2
    apply sumFin_congr; intro k3
    have hinner : ∀ a b,
        sumFin (fun c => if pairColor G a b == k1 && pairColor G a c == k2 && pairColor G b c == k3 then f k1 k2 k3 else 0) =
        f k1 k2 k3 * ((if pairColor G a b == k1 then (1 : Int) else 0) * (boseMesner16 k1 k2 k3 : Int)) := by
      intro a b
      by_cases hab : (pairColor G a b == k1) = true
      · have hab' : pairColor G a b = k1 := by
          cases h : pairColor G a b == k1
          · rw [h] at hab; cases hab
          · exact eq_of_beq h
        have hstep : (fun c => if pairColor G a b == k1 && pairColor G a c == k2 && pairColor G b c == k3 then f k1 k2 k3 else 0) =
            (fun c => f k1 k2 k3 * (if pairColor G a c == k2 && pairColor G c b == k3 then (1 : Int) else 0)) := by
          funext c
          rw [pairColor_symm G c b, hab]
          cases (pairColor G a c == k2) <;> cases (pairColor G b c == k3) <;> simp
        rw [hstep, sumFin_mul_left, hab]
        have hcnt : sumFin (fun c => if pairColor G a c == k2 && pairColor G c b == k3 then (1 : Int) else 0) =
            (boseMesner16 k1 k2 k3 : Int) := by
          have hc := srg16_pairColor_counts hG a b k2 k3
          rw [hab'] at hc
          rw [← hc]
          unfold countFin; rw [← sumFin_ofNat]; apply sumFin_congr; intro c
          cases hcc : (pairColor G a c == k2 && pairColor G c b == k3) <;> simp [hcc]
        rw [hcnt]; simp
      · have hzero : (fun c => if pairColor G a b == k1 && pairColor G a c == k2 && pairColor G b c == k3 then f k1 k2 k3 else 0) =
            fun _ => 0 := by funext c; simp [hab]
        rw [hzero, sumFin_zero, if_neg hab]; simp
    simp only [hinner, sumFin_mul_left, sumFin_mul_right, srg16_pairColor_total hG k1]
  rw [heval G₁ h₁, heval G₂ h₂]

theorem open_problem_2_triple_Q4_blind (f : Int → Int → Int → Int) :
    sumFin (fun a => sumFin (fun b => sumFin (fun c => f (Q4 shrikhande a b) (Q4 shrikhande a c) (Q4 shrikhande b c)))) =
    sumFin (fun a => sumFin (fun b => sumFin (fun c => f (Q4 rook4 a b) (Q4 rook4 a c) (Q4 rook4 b c)))) := by
  simp only [Q4_eq_q4OfColor]
  exact srg16_triple_readout_eq shrikhande_isSRG rook4_isSRG (fun c1 c2 c3 => f (q4OfColor c1) (q4OfColor c2) (q4OfColor c3))

theorem open_problem_2_triple_Q8_blind (f : Int → Int → Int → Int) :
    sumFin (fun a => sumFin (fun b => sumFin (fun c => f (Q8 shrikhande a b) (Q8 shrikhande a c) (Q8 shrikhande b c)))) =
    sumFin (fun a => sumFin (fun b => sumFin (fun c => f (Q8 rook4 a b) (Q8 rook4 a c) (Q8 rook4 b c)))) := by
  simp only [Q8_eq_q8OfColor]
  exact srg16_triple_readout_eq shrikhande_isSRG rook4_isSRG (fun c1 c2 c3 => f (q8OfColor c1) (q8OfColor c2) (q8OfColor c3))

-- Positive Separation Theorem at Minimum Dimension d = 6 (E_4) and Tensor Order r = 4!
def phi4 (Q : Mat 16) : Int :=
  sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d =>
    Q a b * Q a c * Q a d * Q b c * Q b d * Q c d))))

theorem phi4_perm_invariant (Q : Mat 16) (p q : Fin 16 → Fin 16)
    (hpq : ∀ x, p (q x) = x) (hqp : ∀ x, q (p x) = x) :
    phi4 (fun u v => Q (p u) (p v)) = phi4 Q := by
  unfold phi4
  dsimp only
  rw [sumFin_bij p q hpq hqp (fun a => sumFin fun b => sumFin fun c => sumFin fun d =>
    Q a (p b) * Q a (p c) * Q a (p d) * Q (p b) (p c) * Q (p b) (p d) * Q (p c) (p d))]
  apply sumFin_congr; intro a
  rw [sumFin_bij p q hpq hqp (fun b => sumFin fun c => sumFin fun d =>
    Q a b * Q a (p c) * Q a (p d) * Q b (p c) * Q b (p d) * Q (p c) (p d))]
  apply sumFin_congr; intro b
  rw [sumFin_bij p q hpq hqp (fun c => sumFin fun d =>
    Q a b * Q a c * Q a (p d) * Q b c * Q b (p d) * Q c (p d))]
  apply sumFin_congr; intro c
  exact sumFin_bij p q hpq hqp (fun d => Q a b * Q a c * Q a d * Q b c * Q b d * Q c d)

-- Exact Universal Identity: For EVERY srg(16, 6, 2, 2) graph G, Phi_4(Q4 G) = 64 * hom(K4, G)!
-- Proof via our exact algebraic decomposition of Q4 = 4*I + 2*A - J (zero brute force!).
theorem Q4_row_sum {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (u : Fin 16) :
    sumFin (fun v => Q4 G u v) = 0 := by
  have hm := congrFun (congrFun (laplacian_projectors_exact h).2.2.1.1 ⟨0, by omega⟩) u
  have htr := congrFun (congrFun (laplacian_projectors_exact h).1.2.1 u)
  simp only [matMul, Q0, matJ, matZero, Int.one_mul] at hm
  have hsym : (fun v => Q4 G u v) = (fun v => Q4 G v u) := by
    funext v; exact (htr v).symm
  rw [hsym]; exact hm

theorem Q4_sq_entry (G : SimpleGraph 16) (u v : Fin 16) :
    Q4 G u v * Q4 G u v = (if u = v then 8 else 0) + 1 := by
  unfold Q4 matSub matAdd matScale matI matJ adjMat
  by_cases huv : u = v
  · subst huv; simp [G.loopless]
  · cases G.adj u v <;> simp [huv]

theorem Q4_diag (G : SimpleGraph 16) (u : Fin 16) : Q4 G u u = 3 := by
  simp [Q4, matSub, matAdd, matScale, matI, matJ, adjMat_diag_zero]

theorem Q4_symm (G : SimpleGraph 16) (u v : Fin 16) : Q4 G u v = Q4 G v u := by
  unfold Q4 matSub matAdd matScale matI matJ
  by_cases huv : u = v
  · subst huv; rfl
  · have hvu : v ≠ u := fun h => huv h.symm
    simp [huv, hvu, adjMat_symm]

theorem Q4_mul_sum {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (u w : Fin 16) :
    sumFin (fun v => Q4 G u v * Q4 G v w) = 8 * Q4 G u w := by
  have hm := congrFun (congrFun (laplacian_projectors_exact h).2.1.2.1 u) w
  simpa [matMul, matScale] using hm

theorem Q4_triple_sum_eq {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (a b : Fin 16) :
    sumFin (fun d => Q4 G a d * Q4 G a d * Q4 G b d) = 8 * Q4 G a b := by
  have h1 : (fun d => Q4 G a d * Q4 G a d * Q4 G b d) =
      (fun d => (if a = d then (8 : Int) else 0) * Q4 G b d + Q4 G b d) := by
    funext d; rw [Q4_sq_entry, Int.add_mul, Int.one_mul]
  rw [h1, sumFin_add, Q4_row_sum h b, Int.add_zero]
  have h2 : (fun d => (if a = d then (8 : Int) else 0) * Q4 G b d) =
      (fun d => if a = d then 8 * Q4 G b d else 0) := by
    funext d; split <;> simp
  rw [h2, sumFin_delta_right, Q4_symm G b a]

theorem Q4_triple_sum_distinct {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G)
    (a b c : Fin 16) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sumFin (fun d => Q4 G a d * Q4 G b d * Q4 G c d) =
    4 * (Q4 G a b * Q4 G a c + Q4 G a b * Q4 G b c + Q4 G a c * Q4 G b c) - 4 +
    8 * sumFin (fun d => adjMat G a d * adjMat G b d * adjMat G c d) := by
  -- For distinct a, b, c: Q4 x d = (if x = d then 4 else 0) + (2*A x d - 1)
  have hdecomp : ∀ d : Fin 16,
      Q4 G a d * Q4 G b d * Q4 G c d =
      (2 * adjMat G a d - 1) * (2 * adjMat G b d - 1) * (2 * adjMat G c d - 1) +
      (if a = d then 4 * (Q4 G a b * Q4 G a c) else 0) +
      (if b = d then 4 * (Q4 G a b * Q4 G b c) else 0) +
      (if c = d then 4 * (Q4 G a c * Q4 G b c) else 0) := by
    intro d
    by_cases had : a = d
    · subst had
      have hba : b ≠ a := fun e => hab e.symm
      have hca : c ≠ a := fun e => hac e.symm
      simp only [↓reduceIte, hba, hca, Q4_diag, adjMat_diag_zero, Int.mul_zero, Int.zero_sub]
      have hqb : Q4 G b a = 2 * adjMat G b a - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, hba]
      have hqc : Q4 G c a = 2 * adjMat G c a - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, hca]
      rw [Q4_symm G a b, Q4_symm G a c, hqb, hqc]
      rw [Int.mul_assoc 3, Int.mul_assoc (-1)]
      omega
    · by_cases hbd : b = d
      · subst hbd
        have hcb : c ≠ b := fun e => hbc e.symm
        simp only [had, ↓reduceIte, hcb, Q4_diag, adjMat_diag_zero, Int.mul_zero, Int.zero_sub]
        have hqa : Q4 G a b = 2 * adjMat G a b - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, hab]
        have hqc : Q4 G c b = 2 * adjMat G c b - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, hcb]
        rw [Q4_symm G b c, hqa, hqc]
        have h3 : (2 * adjMat G a b - 1) * 3 * (2 * adjMat G c b - 1) = 3 * ((2 * adjMat G a b - 1) * (2 * adjMat G c b - 1)) := by
          rw [Int.mul_comm (2 * adjMat G a b - 1) 3, Int.mul_assoc]
        have hm1 : (2 * adjMat G a b - 1) * (-1) * (2 * adjMat G c b - 1) = (-1) * ((2 * adjMat G a b - 1) * (2 * adjMat G c b - 1)) := by
          rw [Int.mul_comm (2 * adjMat G a b - 1) (-1), Int.mul_assoc]
        rw [h3, hm1]; omega
      · by_cases hcd : c = d
        · subst hcd
          simp only [had, hbd, ↓reduceIte, Q4_diag, adjMat_diag_zero, Int.mul_zero, Int.zero_sub]
          have hqa : Q4 G a c = 2 * adjMat G a c - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, hac]
          have hqb : Q4 G b c = 2 * adjMat G b c - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, hbc]
          rw [hqa, hqb]; omega
        · simp only [had, hbd, hcd, ↓reduceIte, Int.add_zero]
          have hqa : Q4 G a d = 2 * adjMat G a d - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, had]
          have hqb : Q4 G b d = 2 * adjMat G b d - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, hbd]
          have hqc : Q4 G c d = 2 * adjMat G c d - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, hcd]
          rw [hqa, hqb, hqc]
  rw [sumFin_congr hdecomp, sumFin_add, sumFin_add, sumFin_add]
  rw [sumFin_delta_right a, sumFin_delta_right b, sumFin_delta_right c]
  have hexp : ∀ d : Fin 16,
      (2 * adjMat G a d - 1) * (2 * adjMat G b d - 1) * (2 * adjMat G c d - 1) =
      8 * (adjMat G a d * adjMat G b d * adjMat G c d) -
      4 * (adjMat G a d * adjMat G b d) -
      4 * (adjMat G a d * adjMat G c d) -
      4 * (adjMat G b d * adjMat G c d) +
      2 * adjMat G a d + 2 * adjMat G b d + 2 * adjMat G c d - 1 := by
    intro d
    generalize adjMat G a d = x; generalize adjMat G b d = y; generalize adjMat G c d = z
    have h1 : (2 * x - 1) * (2 * y - 1) = (2 * x) * (2 * y) - 2 * x - 2 * y + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    rw [h1, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.mul_one, Int.one_mul]
    have hxy : (2 * x) * (2 * y) = 4 * (x * y) := by
      calc (2 * x) * (2 * y) = 2 * (x * 2 * y) := by simp only [Int.mul_assoc]
        _ = 2 * (2 * x * y) := by rw [Int.mul_comm x 2]
        _ = 2 * (2 * (x * y)) := by rw [Int.mul_assoc]
        _ = 4 * (x * y) := by omega
    have hxyz : (4 * (x * y)) * (2 * z) = 8 * (x * y * z) := by
      calc (4 * (x * y)) * (2 * z) = 4 * ((x * y) * 2 * z) := by simp only [Int.mul_assoc]
        _ = 4 * (2 * (x * y) * z) := by rw [Int.mul_comm (x * y) 2]
        _ = 4 * (2 * (x * y * z)) := by rw [Int.mul_assoc]
        _ = 8 * (x * y * z) := by omega
    have hxz : (2 * x) * (2 * z) = 4 * (x * z) := by
      calc (2 * x) * (2 * z) = 2 * (x * 2 * z) := by simp only [Int.mul_assoc]
        _ = 2 * (2 * x * z) := by rw [Int.mul_comm x 2]
        _ = 2 * (2 * (x * z)) := by rw [Int.mul_assoc]
        _ = 4 * (x * z) := by omega
    have hyz : (2 * y) * (2 * z) = 4 * (y * z) := by
      calc (2 * y) * (2 * z) = 2 * (y * 2 * z) := by simp only [Int.mul_assoc]
        _ = 2 * (2 * y * z) := by rw [Int.mul_comm y 2]
        _ = 2 * (2 * (y * z)) := by rw [Int.mul_assoc]
        _ = 4 * (y * z) := by omega
    rw [hxy, hxyz, hxz, hyz]; omega
  rw [sumFin_congr hexp]
  simp only [sumFin_sub, sumFin_add, sumFin_mul_left, sumFin_const, srg16_sum_adj h, srg16_sum_adj_mul_sym h]
  simp only [hab, hac, hbc, ↓reduceIte]
  omega

-- Now prove phi4 (Q4 G) = 64 * hom4Int G true true true true true true for ANY srg(16, 6, 2, 2) G!
-- We split the outer triple sum (a, b, c) into diagonal (not distinct) and distinct (a, b, c),
-- and evaluate every non-K4 piece purely using srg16_triple_readout_eq + 1 direct calculation on G_S!
-- WAIT: Even cleaner! Notice that `phi4 (Q4 G) - 64 * hom4Int G true...` is a PURE triple sum
-- over (a, b, c) of a function of (pairColor a b, pairColor a c, pairColor b c) PLUS a local
-- 2-regular neighborhood sum over d of (a, b, c in N(d))!
-- Let's prove BOTH the universal identity phi4 (Q4 G) = 64 * hom(K4, G) AND the exact values!

theorem srg16_local_nbr_sum {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) (d : Fin 16) :
    sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then
        8 * Q4 G a b * Q4 G a c * Q4 G b c * (adjMat G a d * adjMat G b d * adjMat G c d)
      else 0))) =
    192 + 64 * sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      adjMat G a b * adjMat G a c * adjMat G b c * (adjMat G a d * adjMat G b d * adjMat G c d)))) := by
  -- For any distinct a, b, c: Q4 x y = 2*A x y - 1, so
  -- 8 * Q_ab * Q_ac * Q_bc = 64*A_ab*A_ac*A_bc - 32*(A_ab*A_ac + A_ab*A_bc + A_ac*A_bc) + 16*(A_ab + A_ac + A_bc) - 8
  have hpoint : ∀ a b c : Fin 16,
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then
        8 * Q4 G a b * Q4 G a c * Q4 G b c * (adjMat G a d * adjMat G b d * adjMat G c d)
       else 0) =
      64 * (adjMat G a b * adjMat G a c * adjMat G b c * (adjMat G a d * adjMat G b d * adjMat G c d)) +
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then
        (-32 * (adjMat G a b * adjMat G a c) - 32 * (adjMat G a b * adjMat G b c) - 32 * (adjMat G a c * adjMat G b c) +
         16 * adjMat G a b + 16 * adjMat G a c + 16 * adjMat G b c - 8) *
        (adjMat G a d * adjMat G b d * adjMat G c d)
       else 0) := by
    intro a b c
    by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · rw [if_pos hdist, if_pos hdist]
      rcases hdist with ⟨hab, hac, hbc⟩
      have hq1 : Q4 G a b = 2 * adjMat G a b - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, hab]
      have hq2 : Q4 G a c = 2 * adjMat G a c - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, hac]
      have hq3 : Q4 G b c = 2 * adjMat G b c - 1 := by simp [Q4, matSub, matAdd, matScale, matI, matJ, hbc]
      rw [hq1, hq2, hq3]
      generalize adjMat G a b = x; generalize adjMat G a c = y; generalize adjMat G b c = z
      generalize adjMat G a d * adjMat G b d * adjMat G c d = w
      have hid : 8 * (2 * x - 1) * (2 * y - 1) * (2 * z - 1) =
          64 * (x * y * z) + (-32 * (x * y) - 32 * (x * z) - 32 * (y * z) + 16 * x + 16 * y + 16 * z - 8) := by
        have h1 : (2 * x - 1) * (2 * y - 1) = 4 * (x * y) - 2 * x - 2 * y + 1 := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
          have : (2 * x) * (2 * y) = 4 * (x * y) := by
            calc (2 * x) * (2 * y) = 2 * (x * 2 * y) := by simp only [Int.mul_assoc]
              _ = 2 * (2 * x * y) := by rw [Int.mul_comm x 2]
              _ = 2 * (2 * (x * y)) := by rw [Int.mul_assoc]
              _ = 4 * (x * y) := by omega
          rw [this]; omega
        have h2 : 8 * (2 * x - 1) * (2 * y - 1) * (2 * z - 1) = 8 * ((4 * (x * y) - 2 * x - 2 * y + 1) * (2 * z - 1)) := by
          rw [← h1]; simp only [Int.mul_assoc]
        rw [h2, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.mul_one, Int.one_mul]
        have hxyz : (4 * (x * y)) * (2 * z) = 8 * (x * y * z) := by
          calc (4 * (x * y)) * (2 * z) = 4 * ((x * y) * 2 * z) := by simp only [Int.mul_assoc]
            _ = 4 * (2 * (x * y) * z) := by rw [Int.mul_comm (x * y) 2]
            _ = 4 * (2 * (x * y * z)) := by rw [Int.mul_assoc]
            _ = 8 * (x * y * z) := by omega
        have hxz : (2 * x) * (2 * z) = 4 * (x * z) := by
          calc (2 * x) * (2 * z) = 2 * (x * 2 * z) := by simp only [Int.mul_assoc]
            _ = 2 * (2 * x * z) := by rw [Int.mul_comm x 2]
            _ = 2 * (2 * (x * z)) := by rw [Int.mul_assoc]
            _ = 4 * (x * z) := by omega
        have hyz : (2 * y) * (2 * z) = 4 * (y * z) := by
          calc (2 * y) * (2 * z) = 2 * (y * 2 * z) := by simp only [Int.mul_assoc]
            _ = 2 * (2 * y * z) := by rw [Int.mul_comm y 2]
            _ = 2 * (2 * (y * z)) := by rw [Int.mul_assoc]
            _ = 4 * (y * z) := by omega
        rw [hxyz, hxz, hyz]; omega
      have hmul : 8 * (2 * x - 1) * (2 * y - 1) * (2 * z - 1) * w =
          (64 * (x * y * z) + (-32 * (x * y) - 32 * (x * z) - 32 * (y * z) + 16 * x + 16 * y + 16 * z - 8)) * w :=
        congrArg (· * w) hid
      rw [hmul, Int.add_mul, Int.mul_assoc]
    · simp only [hdist, ↓reduceIte, Int.add_zero]
      have hzero : adjMat G a b * adjMat G a c * adjMat G b c = 0 := by
        by_cases hab : a = b
        · subst hab; simp [adjMat_diag_zero]
        · by_cases hac : a = c
          · subst hac; simp [adjMat_diag_zero]
          · have hbc : b = c := by
              by_cases h' : b = c
              · exact h'
              · exact absurd ⟨hab, hac, h'⟩ hdist
            subst hbc; simp [adjMat_diag_zero]
      rw [hzero]; simp
  simp only [hpoint, sumFin_add, sumFin_mul_left]
  rw [Int.add_comm]
  congr 1
  -- Now evaluate the local neighborhood count for ANY 6-vertex 2-regular N(d)!
  -- Key facts for fixed d:
  -- 1. sum_x A_xd = 6
  -- 2. For any x with A_xd = 1: sum_y A_xy * A_yd = 2 (since lambda = 2!)
  have hdeg_d : sumFin (fun x => adjMat G x d) = 6 := srg16_sum_adj_left h d
  have hnbr_deg : ∀ x : Fin 16, adjMat G x d * sumFin (fun y => adjMat G x y * adjMat G y d) = 2 * adjMat G x d := by
    intro x
    rw [srg16_sum_adj_mul h x d]
    by_cases hxd : x = d
    · subst hxd; simp [adjMat_diag_zero]
    · simp [hxd]; omega
  -- Count 1: distinct triples (a,b,c) in N(d) = 6 * 5 * 4 = 120
  have hC0 : sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a d * adjMat G b d * adjMat G c d else 0))) = 120 := by
    have hinner : ∀ a b, sumFin (fun c =>
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a d * adjMat G b d * adjMat G c d else 0) =
        if a ≠ b then adjMat G a d * adjMat G b d * (6 - adjMat G a d - adjMat G b d) else 0 := by
      intro a b
      by_cases hab : a = b
      · rw [if_neg (by omega)]
        have hz : (fun c => if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a d * adjMat G b d * adjMat G c d else 0) = fun _ => 0 := by
          funext c; simp [hab]
        rw [hz, sumFin_zero]
      · rw [if_pos hab]
        have hstep : ∀ c, (if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a d * adjMat G b d * adjMat G c d else 0) =
            adjMat G a d * adjMat G b d * (adjMat G c d - (if a = c then adjMat G c d else 0) - (if b = c then adjMat G c d else 0)) := by
          intro c
          by_cases hac : a = c
          · subst hac; have hba : b ≠ a := Ne.symm hab; simp [hab, hba]
          · by_cases hbc : b = c
            · subst hbc; simp [hab]
            · simp [hab, hac, hbc]
        simp only [hstep, sumFin_mul_left, sumFin_sub, hdeg_d, sumFin_delta_right]
    simp only [hinner]
    have hmid : ∀ a, sumFin (fun b => if a ≠ b then adjMat G a d * adjMat G b d * (6 - adjMat G a d - adjMat G b d) else 0) =
        20 * adjMat G a d := by
      intro a
      have hstep : ∀ b, (if a ≠ b then adjMat G a d * adjMat G b d * (6 - adjMat G a d - adjMat G b d) else 0) =
          adjMat G a d * (4 * adjMat G b d - (if a = b then 4 * adjMat G b d else 0)) := by
        intro b
        by_cases hab : a = b
        · subst hab; simp
        · rw [if_pos hab, if_neg hab, Int.sub_zero]
          unfold adjMat; cases G.adj a d <;> cases G.adj b d <;> rfl
      simp only [hstep, sumFin_mul_left, sumFin_sub, hdeg_d, sumFin_delta_right]
      unfold adjMat; cases G.adj a d <;> rfl
    simp only [hmid, sumFin_mul_left, hdeg_d]; rfl
  -- Count 2: distinct triples (a,b,c) in N(d) with a ~ b: 6 * 2 * 4 = 48
  have hC1_ab : sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a b * (adjMat G a d * adjMat G b d * adjMat G c d) else 0))) = 48 := by
    have hinner : ∀ a b, sumFin (fun c =>
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a b * (adjMat G a d * adjMat G b d * adjMat G c d) else 0) =
        4 * (adjMat G a d * (adjMat G a b * adjMat G b d)) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp [adjMat_diag_zero, sumFin_zero]
      · have hstep : ∀ c, (if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a b * (adjMat G a d * adjMat G b d * adjMat G c d) else 0) =
            (adjMat G a d * (adjMat G a b * adjMat G b d)) *
            (adjMat G c d - (if a = c then adjMat G c d else 0) - (if b = c then adjMat G c d else 0)) := by
          intro c
          by_cases hac : a = c
          · subst hac; have hba : b ≠ a := Ne.symm hab; simp [hab, hba]
          · by_cases hbc : b = c
            · subst hbc; simp [hab]
            · simp only [hab, hac, hbc, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Int.sub_zero]
              unfold adjMat; cases G.adj a b <;> cases G.adj a d <;> cases G.adj b d <;> cases G.adj c d <;> rfl
        simp only [hstep, sumFin_mul_left, sumFin_sub, hdeg_d, sumFin_delta_right]
        unfold adjMat; cases G.adj a b <;> cases G.adj a d <;> cases G.adj b d <;> rfl
    simp only [hinner, sumFin_mul_left, hnbr_deg, hdeg_d]; rfl
  -- Count 3: distinct triples (a,b,c) in N(d) with a ~ b and a ~ c: 6 * 2 * 1 = 12
  have hC2_ab_ac : sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a b * adjMat G a c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0))) = 12 := by
    have hinner : ∀ a b, sumFin (fun c =>
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a b * adjMat G a c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0) =
        adjMat G a d * (adjMat G a b * adjMat G b d) * (sumFin (fun c => adjMat G a c * adjMat G c d) - adjMat G a b * adjMat G b d) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp [adjMat_diag_zero, sumFin_zero]
      · have hstep : ∀ c, (if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a b * adjMat G a c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0) =
            (adjMat G a d * (adjMat G a b * adjMat G b d)) *
            (adjMat G a c * adjMat G c d - (if b = c then adjMat G a c * adjMat G c d else 0)) := by
          intro c
          by_cases hac : a = c
          · subst hac; simp [adjMat_diag_zero, hab]
          · by_cases hbc : b = c
            · subst hbc; simp [hab]
            · simp only [hab, hac, hbc, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Int.sub_zero]
              unfold adjMat; cases G.adj a b <;> cases G.adj a c <;> cases G.adj a d <;> cases G.adj b d <;> cases G.adj c d <;> rfl
        simp only [hstep, sumFin_mul_left, sumFin_sub, sumFin_delta_right]
    have hmid : ∀ a, sumFin (fun b =>
        adjMat G a d * (adjMat G a b * adjMat G b d) * (sumFin (fun c => adjMat G a c * adjMat G c d) - adjMat G a b * adjMat G b d)) =
        2 * adjMat G a d := by
      intro a
      have hstep : ∀ b,
          adjMat G a d * (adjMat G a b * adjMat G b d) * (sumFin (fun c => adjMat G a c * adjMat G c d) - adjMat G a b * adjMat G b d) =
          adjMat G a d * (adjMat G a b * adjMat G b d) := by
        intro b
        have hsum := hnbr_deg a
        by_cases had : G.adj a d = true
        · have h2 : sumFin (fun c => adjMat G a c * adjMat G c d) = 2 := by
            unfold adjMat at hsum; simp [had] at hsum; exact hsum
          rw [h2]; unfold adjMat; simp only [had, ↓reduceIte]
          cases G.adj a b <;> cases G.adj b d <;> rfl
        · unfold adjMat; simp [had]
      simp only [hstep, sumFin_mul_left, hnbr_deg]
    simp only [hinner, hmid, sumFin_mul_left, hdeg_d]; rfl
  -- Symmetric permutations for hC1_ac, hC1_bc, hC2_ab_bc, hC2_ac_bc
  have hC1_ac : sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0))) = 48 := by
    rw [← hC1_ab]
    apply sumFin_congr; intro a; rw [sumFin_swap]
    apply sumFin_congr; intro b; apply sumFin_congr; intro c
    have hiff : (a ≠ c ∧ a ≠ b ∧ c ≠ b) ↔ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, Ne.symm h3⟩
    by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · rw [if_pos (hiff.mpr hdist), if_pos hdist]
      have : adjMat G a d * adjMat G c d * adjMat G b d = adjMat G a d * adjMat G b d * adjMat G c d := by
        rw [Int.mul_assoc, Int.mul_comm (adjMat G c d), ← Int.mul_assoc]
      rw [this]
    · rw [if_neg (fun h' => hdist (hiff.mp h')), if_neg hdist]
  have hC1_bc : sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G b c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0))) = 48 := by
    rw [← hC1_ac]
    rw [sumFin_swap]
    apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c
    have hiff : (b ≠ a ∧ b ≠ c ∧ a ≠ c) ↔ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨Ne.symm h1, h3, h2⟩
    by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · rw [if_pos (hiff.mpr hdist), if_pos hdist]
      rw [Int.mul_comm (adjMat G b d) (adjMat G a d)]
    · rw [if_neg (fun h' => hdist (hiff.mp h')), if_neg hdist]
  have hC2_ab_bc : sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a b * adjMat G b c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0))) = 12 := by
    rw [← hC2_ab_ac]
    rw [sumFin_swap]
    apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c
    have hiff : (b ≠ a ∧ b ≠ c ∧ a ≠ c) ↔ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨Ne.symm h1, h3, h2⟩
    by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · rw [if_pos (hiff.mpr hdist), if_pos hdist, adjMat_symm G b a]
      rw [Int.mul_comm (adjMat G b d) (adjMat G a d)]
    · rw [if_neg (fun h' => hdist (hiff.mp h')), if_neg hdist]
  have hC2_ac_bc : sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a c * adjMat G b c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0))) = 12 := by
    rw [← hC2_ab_bc]
    apply sumFin_congr; intro a; rw [sumFin_swap]
    apply sumFin_congr; intro b; apply sumFin_congr; intro c
    have hiff : (a ≠ c ∧ a ≠ b ∧ c ≠ b) ↔ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, Ne.symm h3⟩
    by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · rw [if_pos (hiff.mpr hdist), if_pos hdist, adjMat_symm G c b]
      have : adjMat G a d * adjMat G c d * adjMat G b d = adjMat G a d * adjMat G b d * adjMat G c d := by
        rw [Int.mul_assoc, Int.mul_comm (adjMat G c d), ← Int.mul_assoc]
      rw [this]
    · rw [if_neg (fun h' => hdist (hiff.mp h')), if_neg hdist]
  -- Combine all 7 terms: -32*(12+12+12) + 16*(48+48+48) - 8*120 = 192!
  have hsplit : ∀ a b c : Fin 16,
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then
        (-32 * (adjMat G a b * adjMat G a c) - 32 * (adjMat G a b * adjMat G b c) - 32 * (adjMat G a c * adjMat G b c) +
         16 * adjMat G a b + 16 * adjMat G a c + 16 * adjMat G b c - 8) *
        (adjMat G a d * adjMat G b d * adjMat G c d)
       else 0) =
      (-32) * (if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a b * adjMat G a c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0) +
      (-32) * (if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a b * adjMat G b c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0) +
      (-32) * (if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a c * adjMat G b c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0) +
      16 * (if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a b * (adjMat G a d * adjMat G b d * adjMat G c d) else 0) +
      16 * (if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0) +
      16 * (if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G b c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0) +
      (-8) * (if a ≠ b ∧ a ≠ c ∧ b ≠ c then adjMat G a d * adjMat G b d * adjMat G c d else 0) := by
    intro a b c
    by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · simp only [hdist.1, hdist.2.1, hdist.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      generalize adjMat G a b = x; generalize adjMat G a c = y; generalize adjMat G b c = z
      generalize adjMat G a d * adjMat G b d * adjMat G c d = w
      rw [Int.sub_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.sub_mul, Int.sub_mul]
      simp only [Int.mul_assoc]; omega
    · simp [hdist]
  simp only [hsplit, sumFin_add, sumFin_mul_left, hC2_ab_ac, hC2_ab_bc, hC2_ac_bc, hC1_ab, hC1_ac, hC1_bc, hC0]
  rfl

def Ftriple16 (c1 c2 c3 : Fin 3) : Int :=
  let q1 := q4OfColor c1
  let q2 := q4OfColor c2
  let q3 := q4OfColor c3
  if c1.val == 0 then q1 * q2 * q3 * (8 * q2)
  else if c2.val == 0 then q1 * q2 * q3 * (8 * q1)
  else if c3.val == 0 then q1 * q2 * q3 * (8 * q1)
  else q1 * q2 * q3 * (4 * (q1 * q2 + q1 * q3 + q2 * q3) - 4)

theorem shiftZ4_neg_self (a : Fin 16) : shiftZ4 (negZ4 a) a = ⟨0, by omega⟩ := by
  revert a; decide

theorem Ftriple16_shrikhande_zero :
    sumFin (fun b => sumFin (fun c =>
      Ftriple16 (pairColor shrikhande ⟨0, by omega⟩ b) (pairColor shrikhande ⟨0, by omega⟩ c) (pairColor shrikhande b c))) = -192 := by
  decide

theorem K4_all_edges_true :
    K4.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true ∧ K4.adj ⟨0, by omega⟩ ⟨2, by omega⟩ = true ∧
    K4.adj ⟨0, by omega⟩ ⟨3, by omega⟩ = true ∧ K4.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = true ∧
    K4.adj ⟨1, by omega⟩ ⟨3, by omega⟩ = true ∧ K4.adj ⟨2, by omega⟩ ⟨3, by omega⟩ = true := by
  decide

-- Master Algebraic Identity for Open Problem 2:
-- For EVERY srg(16, 6, 2, 2) graph G, Phi_4(Q_4(G)) = 64 * hom(K_4, G)!
theorem phi4_Q4_eq_64_homK4 {G : SimpleGraph 16} (h : IsSRG 16 6 2 2 G) :
    phi4 (Q4 G) = 64 * (homCount K4.adj G : Int) := by
  have hfactor : phi4 (Q4 G) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c =>
        Q4 G a b * Q4 G a c * Q4 G b c * sumFin (fun d => Q4 G a d * Q4 G b d * Q4 G c d)))) := by
    unfold phi4
    apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro d
    have hm : ∀ u v w x y z : Int, u * v * w * x * y * z = (u * v * x) * (w * y * z) := by
      intro u v w x y z
      calc u * v * w * x * y * z = ((u * v) * (w * x)) * (y * z) := by simp only [Int.mul_assoc]
        _ = ((u * v) * (x * w)) * (y * z) := by rw [Int.mul_comm w x]
        _ = (u * v * x) * (w * y * z) := by simp only [Int.mul_assoc]
    exact hm _ _ _ _ _ _
  have hpoint : ∀ a b c : Fin 16,
      Q4 G a b * Q4 G a c * Q4 G b c * sumFin (fun d => Q4 G a d * Q4 G b d * Q4 G c d) =
      Ftriple16 (pairColor G a b) (pairColor G a c) (pairColor G b c) +
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then
        sumFin (fun d => 8 * Q4 G a b * Q4 G a c * Q4 G b c * (adjMat G a d * adjMat G b d * adjMat G c d))
       else 0) := by
    intro a b c
    by_cases hab : a = b
    · subst hab
      have h0 : (pairColor G a a).val = 0 := by simp [pairColor]
      have hnd : ¬ (a ≠ a ∧ a ≠ c ∧ a ≠ c) := fun h => h.1 rfl
      simp only [hnd, ↓reduceIte, Int.add_zero]
      dsimp only [Ftriple16]
      simp only [h0, beq_self_eq_true, ↓reduceIte, ← Q4_eq_q4OfColor]
      rw [Q4_triple_sum_eq h a c]
    · by_cases hac : a = c
      · subst hac
        have h0 : (pairColor G a a).val = 0 := by simp [pairColor]
        have hne : (pairColor G a b).val ≠ 0 := by
          unfold pairColor; simp only [hab, ↓reduceIte]; cases G.adj a b <;> decide
        have hnd : ¬ (a ≠ b ∧ a ≠ a ∧ b ≠ a) := fun h => h.2.1 rfl
        simp only [hnd, ↓reduceIte, Int.add_zero]
        dsimp only [Ftriple16]
        simp only [h0, beq_self_eq_true, ↓reduceIte, ← Q4_eq_q4OfColor]
        have hne' : ((pairColor G a b).val == 0) = false := beq_false_of_ne hne
        rw [hne']; simp only [Bool.false_eq_true, ↓reduceIte]
        have hre : (fun d => Q4 G a d * Q4 G b d * Q4 G a d) = (fun d => Q4 G a d * Q4 G a d * Q4 G b d) := by
          funext d; rw [Int.mul_assoc, Int.mul_comm (Q4 G b d) (Q4 G a d), ← Int.mul_assoc]
        rw [hre, Q4_triple_sum_eq h a b]
      · by_cases hbc : b = c
        · subst hbc
          have h0 : (pairColor G b b).val = 0 := by simp [pairColor]
          have hne : (pairColor G a b).val ≠ 0 := by
            unfold pairColor; simp only [hab, ↓reduceIte]; cases G.adj a b <;> decide
          have hnd : ¬ (a ≠ b ∧ a ≠ b ∧ b ≠ b) := fun h => h.2.2 rfl
          simp only [hnd, ↓reduceIte, Int.add_zero]
          dsimp only [Ftriple16]
          simp only [h0, beq_self_eq_true, ↓reduceIte, ← Q4_eq_q4OfColor]
          have hne' : ((pairColor G a b).val == 0) = false := beq_false_of_ne hne
          rw [hne']; simp only [Bool.false_eq_true, ↓reduceIte]
          have hre : (fun d => Q4 G a d * Q4 G b d * Q4 G b d) = (fun d => Q4 G b d * Q4 G b d * Q4 G a d) := by
            funext d; rw [Int.mul_assoc, Int.mul_comm (Q4 G a d) (Q4 G b d * Q4 G b d)]
          rw [hre, Q4_triple_sum_eq h b a, Q4_symm G b a]
        · have hne1 : ((pairColor G a b).val == 0) = false := by
            unfold pairColor; simp only [hab, ↓reduceIte]; cases G.adj a b <;> rfl
          have hne2 : ((pairColor G a c).val == 0) = false := by
            unfold pairColor; simp only [hac, ↓reduceIte]; cases G.adj a c <;> rfl
          have hne3 : ((pairColor G b c).val == 0) = false := by
            unfold pairColor; simp only [hbc, ↓reduceIte]; cases G.adj b c <;> rfl
          simp only [hab, hac, hbc, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          dsimp only [Ftriple16]
          rw [hne1, hne2, hne3]; simp only [Bool.false_eq_true, ↓reduceIte, ← Q4_eq_q4OfColor]
          rw [Q4_triple_sum_distinct h a b c hab hac hbc, Int.mul_add]
          congr 1
          rw [← sumFin_mul_left, ← sumFin_mul_left]
          apply sumFin_congr; intro d
          have : Q4 G a b * Q4 G a c * Q4 G b c * (8 * (adjMat G a d * adjMat G b d * adjMat G c d)) =
              8 * Q4 G a b * Q4 G a c * Q4 G b c * (adjMat G a d * adjMat G b d * adjMat G c d) := by
            rw [← Int.mul_assoc (Q4 G a b * Q4 G a c * Q4 G b c) 8,
                Int.mul_comm (Q4 G a b * Q4 G a c * Q4 G b c) 8]
            simp only [Int.mul_assoc]
          exact this
  rw [hfactor]
  simp only [hpoint, sumFin_add]
  have hpart1 : sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      Ftriple16 (pairColor G a b) (pairColor G a c) (pairColor G b c)))) = -3072 := by
    rw [srg16_triple_readout_eq h shrikhande_isSRG Ftriple16]
    have hshift : ∀ a : Fin 16,
        sumFin (fun b => sumFin (fun c => Ftriple16 (pairColor shrikhande a b) (pairColor shrikhande a c) (pairColor shrikhande b c))) =
        sumFin (fun b => sumFin (fun c => Ftriple16 (pairColor shrikhande ⟨0, by omega⟩ b) (pairColor shrikhande ⟨0, by omega⟩ c) (pairColor shrikhande b c))) := by
      intro a
      have ha0 := shiftZ4_neg_self a
      have hpc : ∀ u v, pairColor shrikhande (shiftZ4 (negZ4 a) u) (shiftZ4 (negZ4 a) v) = pairColor shrikhande u v := by
        intro u v; unfold pairColor
        rw [shrikhande_shift]
        by_cases huv : u = v
        · subst huv; simp
        · have hne : shiftZ4 (negZ4 a) u ≠ shiftZ4 (negZ4 a) v := fun e => huv (by
            have := congrArg (shiftZ4 a) e; rwa [shiftZ4_inv_right, shiftZ4_inv_right] at this)
          simp [huv, hne]
      rw [← ha0]
      symm
      rw [← sumFin_bij (shiftZ4 (negZ4 a)) (shiftZ4 a) (shiftZ4_inv_left a) (shiftZ4_inv_right a)]
      apply sumFin_congr; intro b
      rw [← sumFin_bij (shiftZ4 (negZ4 a)) (shiftZ4 a) (shiftZ4_inv_left a) (shiftZ4_inv_right a)]
      apply sumFin_congr; intro c
      rw [hpc a b, hpc a c, hpc b c]
    rw [sumFin_congr hshift, sumFin_const, Ftriple16_shrikhande_zero]; rfl
  have hpart2 : sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if a ≠ b ∧ a ≠ c ∧ b ≠ c then
        sumFin (fun d => 8 * Q4 G a b * Q4 G a c * Q4 G b c * (adjMat G a d * adjMat G b d * adjMat G c d))
      else 0))) =
      3072 + 64 * (homCount K4.adj G : Int) := by
    have hpulld : ∀ a b c : Fin 16,
        (if a ≠ b ∧ a ≠ c ∧ b ≠ c then
          sumFin (fun d => 8 * Q4 G a b * Q4 G a c * Q4 G b c * (adjMat G a d * adjMat G b d * adjMat G c d))
         else 0) =
        sumFin (fun d => if a ≠ b ∧ a ≠ c ∧ b ≠ c then
          8 * Q4 G a b * Q4 G a c * Q4 G b c * (adjMat G a d * adjMat G b d * adjMat G c d) else 0) := by
      intro a b c; by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
      · simp [hd]
      · simp [hd, sumFin_zero]
    simp only [hpulld]
    have sw : ∀ (g : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Int),
        sumFin (fun a => sumFin (fun b => sumFin (fun c => sumFin (fun d => g a b c d)))) =
        sumFin (fun d => sumFin (fun a => sumFin (fun b => sumFin (fun c => g a b c d)))) := by
      intro g
      have s1 : ∀ a b, sumFin (fun c => sumFin (fun d => g a b c d)) = sumFin (fun d => sumFin (fun c => g a b c d)) :=
        fun a b => sumFin_swap _
      simp only [s1]
      have s2 : ∀ a, sumFin (fun b => sumFin (fun d => sumFin (fun c => g a b c d))) =
          sumFin (fun d => sumFin (fun b => sumFin (fun c => g a b c d))) :=
        fun a => sumFin_swap _
      simp only [s2]
      exact sumFin_swap _
    rw [sw]
    simp only [srg16_local_nbr_sum h, sumFin_add, sumFin_const, sumFin_mul_left]
    have hK4_eq : sumFin (fun d => sumFin (fun a => sumFin (fun b => sumFin (fun c =>
        adjMat G a b * adjMat G a c * adjMat G b c * (adjMat G a d * adjMat G b d * adjMat G c d))))) =
        (homCount K4.adj G : Int) := by
      rw [← sw]
      rw [homCount_four_simple_int (G := G) K4]
      have hK4 := K4_all_edges_true
      rw [hK4.1, hK4.2.1, hK4.2.2.1, hK4.2.2.2.1, hK4.2.2.2.2.1, hK4.2.2.2.2.2]
      unfold hom4Int edgeFac
      apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c; apply sumFin_congr; intro d
      simp only [↓reduceIte]
      have hm : ∀ u v w x y z : Int, u * v * x * (w * y * z) = u * v * w * x * y * z := by
        intro u v w x y z
        calc u * v * x * (w * y * z) = ((u * v) * (x * w)) * (y * z) := by simp only [Int.mul_assoc]
          _ = ((u * v) * (w * x)) * (y * z) := by rw [Int.mul_comm x w]
          _ = u * v * w * x * y * z := by simp only [Int.mul_assoc]
      exact hm _ _ _ _ _ _
    rw [hK4_eq]; rfl
  rw [hpart1, hpart2]; omega

theorem phi4_Q4_shrikhande : phi4 (Q4 shrikhande) = 0 := by
  rw [phi4_Q4_eq_64_homK4 shrikhande_isSRG, hom_K4_shrikhande]; rfl

theorem phi4_Q4_rook4 : phi4 (Q4 rook4) = 12288 := by
  rw [phi4_Q4_eq_64_homK4 rook4_isSRG, hom_K4_rook4]; rfl

-- MASTER THEOREM FOR OPEN PROBLEM 2:
-- 1. Spectral projectors Q0 (dim 1), Q4 (dim 6), Q8 (dim 9) satisfy exact orthogonality,
--    idempotence, completeness, Laplacian eigenequations, and ranks (1, 6, 9).
-- 2. Negative bounds:
--    - dim 1 (E_0): Q0 is identical (J) on G_S and G_R.
--    - Node-level (1-tuple): diagonals (Q0, Q4, Q8)_{vv} = (1, 3, 9) are constant & identical.
--    - Pairwise (2-tuple), 3-tuple, and 2-WL: every arbitrary 3-point readout on Q4 or Q8 agrees!
-- 3. Positive separation at minimum dimension d = 6 (E_4) and 4-point tensor order:
--    - Q4_shrikhande and Q4_rook4 are NOT permutation-similar.
--    - Canonical S_16 x O(6)-invariant 4-point Gram polynomial phi4 separates them:
--      phi4(8*P_4(G_S)) = 0 != 12288 = phi4(8*P_4(G_R)) (i.e. Phi_4(P_4) = 0 vs 3/64)!
theorem open_problem_2_complete :
    (∀ v : Fin 16, Q0 v v = 1 ∧ Q4 shrikhande v v = 3 ∧ Q4 rook4 v v = 3 ∧
                   Q8 shrikhande v v = 9 ∧ Q8 rook4 v v = 9) ∧
    (∀ f : Int → Int → Int → Int,
      sumFin (fun a => sumFin (fun b => sumFin (fun c => f (Q4 shrikhande a b) (Q4 shrikhande a c) (Q4 shrikhande b c)))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => f (Q4 rook4 a b) (Q4 rook4 a c) (Q4 rook4 b c))))) ∧
    (∀ f : Int → Int → Int → Int,
      sumFin (fun a => sumFin (fun b => sumFin (fun c => f (Q8 shrikhande a b) (Q8 shrikhande a c) (Q8 shrikhande b c)))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => f (Q8 rook4 a b) (Q8 rook4 a c) (Q8 rook4 b c))))) ∧
    (¬ ∃ (p q : Fin 16 → Fin 16), (∀ x, p (q x) = x) ∧ (∀ x, q (p x) = x) ∧
        (∀ u v, Q4 rook4 (p u) (p v) = Q4 shrikhande u v)) ∧
    (phi4 (Q4 shrikhande) = 0 ∧ phi4 (Q4 rook4) = 12288) := by
  refine ⟨?_, open_problem_2_triple_Q4_blind, open_problem_2_triple_Q8_blind, Q4_not_perm_similar,
          ⟨phi4_Q4_shrikhande, phi4_Q4_rook4⟩⟩
  intro v
  refine ⟨rfl, Q4_diag shrikhande v, Q4_diag rook4 v, ?_, ?_⟩ <;>
  · simp [Q8, matAdd, matSub, matScale, matI, matJ, adjMat_diag_zero]

-- ============================================================================
-- SECTION 4: Open Problem 3 — Exponential Cospectral SRG Fibers & Fraction -> 1
-- ============================================================================

-- Helper lemmas for Fin (m * m) <-> Fin m x Fin m
def pairIdx {m : Nat} (r c : Fin m) : Fin (m * m) :=
  ⟨r.val * m + c.val, by
    have hr := r.isLt
    have hc := c.isLt
    have h1 : (r.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m hr
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

def idxRow {m : Nat} (hm : 0 < m) (u : Fin (m * m)) : Fin m :=
  ⟨u.val / m, Nat.div_lt_of_lt_mul u.isLt⟩

def idxCol {m : Nat} (hm : 0 < m) (u : Fin (m * m)) : Fin m :=
  ⟨u.val % m, Nat.mod_lt u.val hm⟩

theorem idxRow_pairIdx {m : Nat} (hm : 0 < m) (r c : Fin m) :
    idxRow hm (pairIdx r c) = r := by
  apply Fin.ext
  simp only [idxRow, pairIdx]
  have h1 : (r.val * m + c.val) / m = r.val + c.val / m := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm, Nat.add_comm]
  rw [h1, Nat.div_eq_of_lt c.isLt, Nat.add_zero]

theorem idxCol_pairIdx {m : Nat} (hm : 0 < m) (r c : Fin m) :
    idxCol hm (pairIdx r c) = c := by
  apply Fin.ext
  simp only [idxCol, pairIdx]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]

theorem pairIdx_idxRow_idxCol {m : Nat} (hm : 0 < m) (u : Fin (m * m)) :
    pairIdx (idxRow hm u) (idxCol hm u) = u := by
  apply Fin.ext
  simp only [pairIdx, idxRow, idxCol]
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem pairIdx_inj {m : Nat} (hm : 0 < m) {r1 c1 r2 c2 : Fin m}
    (h : pairIdx r1 c1 = pairIdx r2 c2) : r1 = r2 ∧ c1 = c2 := by
  constructor
  · have := congrArg (idxRow hm) h; rwa [idxRow_pairIdx, idxRow_pairIdx] at this
  · have := congrArg (idxCol hm) h; rwa [idxCol_pairIdx, idxCol_pairIdx] at this

-- Nat sum lemmas
theorem sumFinNat_add {n : Nat} (f g : Fin n → Nat) :
    sumFinNat (fun i => f i + g i) = sumFinNat f + sumFinNat g := by
  have h := sumFin_add (fun i => (f i : Int)) (fun i => (g i : Int))
  have h1 : (fun i => (f i : Int) + (g i : Int)) = (fun i => ((f i + g i : Nat) : Int)) := by
    funext i; omega
  rw [h1, sumFin_ofNat, sumFin_ofNat, sumFin_ofNat] at h; omega

theorem sumFinNat_const {n : Nat} (c : Nat) :
    sumFinNat (n := n) (fun _ => c) = n * c := by
  have h := sumFin_const (n := n) (c : Int)
  rw [sumFin_ofNat] at h; omega

theorem sumFinNat_zero {n : Nat} : sumFinNat (n := n) (fun _ => 0) = 0 := by
  rw [sumFinNat_const]; omega

theorem sumFinNat_delta_right {n : Nat} (a : Fin n) (f : Fin n → Nat) :
    sumFinNat (fun i => if a = i then f i else 0) = f a := by
  have h := sumFin_delta_right a (fun i => (f i : Int))
  have h1 : (fun i => if a = i then (f i : Int) else 0) = (fun i => ((if a = i then f i else 0 : Nat) : Int)) := by
    funext i; split <;> rfl
  rw [h1, sumFin_ofNat] at h; omega

theorem sumFinNat_count_ne {n : Nat} (a : Fin n) :
    sumFinNat (fun i => if i ≠ a then 1 else 0) = n - 1 := by
  have h1 : sumFinNat (fun i : Fin n => (if i ≠ a then 1 else 0) + (if a = i then 1 else 0)) = n := by
    have hpt : ∀ i : Fin n, (if i ≠ a then 1 else 0) + (if a = i then 1 else 0) = 1 := by
      intro i; by_cases hia : i = a
      · subst hia; simp
      · have hai : a ≠ i := Ne.symm hia; simp [hia, hai]
    rw [sumFinNat_congr hpt, sumFinNat_const, Nat.mul_one]
  rw [sumFinNat_add, sumFinNat_delta_right] at h1; omega

theorem sumFinNat_count_ne2 {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    sumFinNat (fun i => if i ≠ a ∧ i ≠ b then 1 else 0) = n - 2 := by
  have h1 : sumFinNat (fun i : Fin n =>
      (if i ≠ a ∧ i ≠ b then 1 else 0) + (if a = i then 1 else 0) + (if b = i then 1 else 0)) = n := by
    have hpt : ∀ i : Fin n,
        (if i ≠ a ∧ i ≠ b then 1 else 0) + (if a = i then 1 else 0) + (if b = i then 1 else 0) = 1 := by
      intro i
      by_cases hia : i = a
      · subst hia; have hba : b ≠ i := Ne.symm hab; simp [hba]
      · by_cases hib : i = b
        · subst hib; simp [hab]
        · have hai : a ≠ i := Ne.symm hia
          have hbi : b ≠ i := Ne.symm hib
          simp [hia, hib, hai, hbi]
    rw [sumFinNat_congr hpt, sumFinNat_const, Nat.mul_one]
  rw [sumFinNat_add, sumFinNat_add, sumFinNat_delta_right, sumFinNat_delta_right] at h1
  omega

-- Double sum equivalence: sumFinNat over Fin (m * m) = double sumFinNat over Fin m x Fin m
theorem foldl_append_nat {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    (l₁ ++ l₂).foldl (fun acc x => acc + f x) 0 =
    l₁.foldl (fun acc x => acc + f x) 0 + l₂.foldl (fun acc x => acc + f x) 0 := by
  rw [List.foldl_append, foldl_add_nat]

theorem foldl_flatMap_nat {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    (l.flatMap g).foldl (fun acc y => acc + f y) 0 =
    l.foldl (fun acc x => acc + (g x).foldl (fun acc2 y => acc2 + f y) 0) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_append_nat, foldl_add_nat t, ih]

theorem foldl_perm_nat {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) (f : α → Nat) :
    l₁.foldl (fun acc x => acc + f x) 0 = l₂.foldl (fun acc x => acc + f x) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat _ f (f x), foldl_add_nat _ f (f x), ih]
  | swap x y l =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [Nat.add_comm (f y) (f x)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem foldl_map_nat {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    (l.map g).foldl (fun acc y => acc + f y) 0 = l.foldl (fun acc x => acc + f (g x)) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat (t.map g) f, foldl_add_nat t (fun x => f (g x)), ih]

theorem nodup_flatMap_pairIdx {m : Nat} (hm : 0 < m) :
    ((List.finRange m).flatMap (fun r => (List.finRange m).map (fun c => pairIdx r c))).Nodup := by
  have hgen : ∀ (rs : List (Fin m)), rs.Nodup →
      (rs.flatMap (fun r => (List.finRange m).map (fun c => pairIdx r c))).Nodup := by
    intro rs hrs
    induction rs with
    | nil => exact List.nodup_nil
    | cons r t ih =>
      rw [List.nodup_cons] at hrs
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hrs.2, ?_⟩
      · exact nodup_map_of_inj (fun c1 c2 h => (pairIdx_inj hm h).2) (List.nodup_finRange m)
      · intro x hx y hy hxy
        subst hxy
        rcases List.mem_map.mp hx with ⟨c1, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨r2, hr2, hmem⟩
        rcases List.mem_map.mp hmem with ⟨c2, _, heq⟩
        have hr_eq := (pairIdx_inj hm heq).1
        exact hrs.1 (hr_eq ▸ hr2)
  exact hgen (List.finRange m) (List.nodup_finRange m)

theorem sumFinNat_prod {m : Nat} (hm : 0 < m) (f : Fin (m * m) → Nat) :
    sumFinNat f = sumFinNat (fun r : Fin m => sumFinNat (fun c : Fin m => f (pairIdx r c))) := by
  let L := (List.finRange m).flatMap (fun r => (List.finRange m).map (fun c => pairIdx r c))
  have hperm : L.Perm (List.finRange (m * m)) := by
    refine (List.perm_ext_iff_of_nodup (nodup_flatMap_pairIdx hm) (List.nodup_finRange (m * m))).mpr ?_
    intro u
    constructor
    · intro _; exact List.mem_finRange u
    · intro _
      refine List.mem_flatMap.mpr ⟨idxRow hm u, List.mem_finRange _, ?_⟩
      exact List.mem_map.mpr ⟨idxCol hm u, List.mem_finRange _, pairIdx_idxRow_idxCol hm u⟩
  unfold sumFinNat
  rw [← foldl_perm_nat hperm f]
  rw [foldl_flatMap_nat]
  congr 1; funext acc r; rw [foldl_map_nat]

-- ============================================================================
-- Latin Squares & Explicit Block-Flip Family (2^(k^2) Latin Squares of Order 2k)
-- ============================================================================

structure LatinSquare (m : Nat) where
  val : Fin m → Fin m → Fin m
  rowInv : Fin m → Fin m → Fin m
  colInv : Fin m → Fin m → Fin m
  val_rowInv : ∀ r s, val r (rowInv r s) = s
  rowInv_val : ∀ r c, rowInv r (val r c) = c
  val_colInv : ∀ c s, val (colInv c s) c = s
  colInv_val : ∀ r c, colInv c (val r c) = r

theorem LatinSquare.row_inj {m : Nat} (L : LatinSquare m) {r c1 c2 : Fin m}
    (h : L.val r c1 = L.val r c2) : c1 = c2 := by
  have := congrArg (L.rowInv r) h
  rwa [L.rowInv_val, L.rowInv_val] at this

theorem LatinSquare.col_inj {m : Nat} (L : LatinSquare m) {r1 r2 c : Fin m}
    (h : L.val r1 c = L.val r2 c) : r1 = r2 := by
  have := congrArg (L.colInv c) h
  rwa [L.colInv_val, L.colInv_val] at this

-- Explicit Block-Flip Latin Square of order 2*k from any k x k Bool matrix B!
def boolBit (b : Bool) : Nat := if b then 1 else 0

def blockFlipVal (k : Nat) (hk : 0 < k) (B : Fin k → Fin k → Bool) (r c : Fin (2 * k)) : Fin (2 * k) :=
  let a : Fin k := ⟨r.val / 2, by omega⟩
  let b : Fin k := ⟨c.val / 2, by omega⟩
  let p := r.val % 2
  let q := c.val % 2
  ⟨2 * ((a.val + b.val) % k) + (p + q + boolBit (B a b)) % 2, by
    have hmod : (a.val + b.val) % k < k := Nat.mod_lt _ hk
    omega⟩

def blockFlipRowInv (k : Nat) (hk : 0 < k) (B : Fin k → Fin k → Bool) (r s : Fin (2 * k)) : Fin (2 * k) :=
  let a : Fin k := ⟨r.val / 2, by omega⟩
  let sv := s.val / 2
  let b : Fin k := ⟨(sv + k - a.val) % k, Nat.mod_lt _ hk⟩
  let p := r.val % 2
  let t := s.val % 2
  ⟨2 * b.val + (t + p + boolBit (B a b)) % 2, by
    have hb := b.isLt; omega⟩

def blockFlipColInv (k : Nat) (hk : 0 < k) (B : Fin k → Fin k → Bool) (c s : Fin (2 * k)) : Fin (2 * k) :=
  let b : Fin k := ⟨c.val / 2, by omega⟩
  let sv := s.val / 2
  let a : Fin k := ⟨(sv + k - b.val) % k, Nat.mod_lt _ hk⟩
  let q := c.val % 2
  let t := s.val % 2
  ⟨2 * a.val + (t + q + boolBit (B a b)) % 2, by
    have ha := a.isLt; omega⟩

theorem mod_add_sub_cancel {k a s : Nat} (ha : a < k) (hs : s < k) :
    (a + (s + k - a) % k) % k = s := by
  by_cases h : a ≤ s
  · have h1 : s + k - a = (s - a) + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : s - a < k)]
    have h2 : a + (s - a) = s := by omega
    rw [h2, Nat.mod_eq_of_lt hs]
  · have h1 : s + k - a < k := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : a + (s + k - a) = s + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hs]

theorem mod_sub_add_cancel {k a b : Nat} (ha : a < k) (hb : b < k) :
    ((a + b) % k + k - a) % k = b := by
  by_cases h : a + b < k
  · rw [Nat.mod_eq_of_lt h]
    have h1 : a + b + k - a = b + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have h1 : (a + b) % k = a + b - k := by
      calc (a + b) % k = ((a + b - k) + k) % k := by congr 1; omega
        _ = (a + b - k) % k := Nat.add_mod_right _ _
        _ = a + b - k := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : a + b - k + k - a = b := by omega
    rw [h2, Nat.mod_eq_of_lt hb]

theorem div2_two_mul_add_mod2 (x y : Nat) : (2 * x + y % 2) / 2 = x := by omega
theorem mod2_two_mul_add_mod2 (x y : Nat) : (2 * x + y % 2) % 2 = y % 2 := by omega
theorem bit_xor_cancel (p q t : Nat) : (p + (q + p + t) % 2 + t) % 2 = q % 2 := by omega
theorem bit_xor_cancel2 (p q t : Nat) : ((p + q + t) % 2 + p + t) % 2 = q % 2 := by omega

def blockFlipLS (k : Nat) (hk : 0 < k) (B : Fin k → Fin k → Bool) : LatinSquare (2 * k) where
  val := blockFlipVal k hk B
  rowInv := blockFlipRowInv k hk B
  colInv := blockFlipColInv k hk B
  val_rowInv := by
    intro r s
    apply Fin.ext
    simp only [blockFlipVal, blockFlipRowInv, div2_two_mul_add_mod2, mod2_two_mul_add_mod2]
    have ha : r.val / 2 < k := by omega
    have hs : s.val / 2 < k := by omega
    rw [mod_add_sub_cancel ha hs, bit_xor_cancel]
    omega
  rowInv_val := by
    intro r c
    apply Fin.ext
    simp only [blockFlipVal, blockFlipRowInv, div2_two_mul_add_mod2, mod2_two_mul_add_mod2]
    have ha : r.val / 2 < k := by omega
    have hb : c.val / 2 < k := by omega
    simp only [mod_sub_add_cancel ha hb]
    rw [bit_xor_cancel2]
    omega
  val_colInv := by
    intro c s
    apply Fin.ext
    simp only [blockFlipVal, blockFlipColInv, div2_two_mul_add_mod2, mod2_two_mul_add_mod2]
    have hb : c.val / 2 < k := by omega
    have hs : s.val / 2 < k := by omega
    rw [Nat.add_comm ((s.val / 2 + k - c.val / 2) % k) (c.val / 2), mod_add_sub_cancel hb hs]
    have hbit : ((s.val % 2 + c.val % 2 + boolBit (B ⟨(s.val / 2 + k - c.val / 2) % k, Nat.mod_lt _ hk⟩ ⟨c.val / 2, hb⟩)) % 2 +
                 c.val % 2 + boolBit (B ⟨(s.val / 2 + k - c.val / 2) % k, Nat.mod_lt _ hk⟩ ⟨c.val / 2, hb⟩)) % 2 = s.val % 2 := by omega
    rw [hbit]; omega
  colInv_val := by
    intro r c
    apply Fin.ext
    simp only [blockFlipVal, blockFlipColInv, div2_two_mul_add_mod2, mod2_two_mul_add_mod2]
    have ha : r.val / 2 < k := by omega
    have hb : c.val / 2 < k := by omega
    have hac : ((r.val / 2 + c.val / 2) % k + k - c.val / 2) % k = r.val / 2 := by
      rw [Nat.add_comm (r.val / 2) (c.val / 2)]; exact mod_sub_add_cancel hb ha
    simp only [hac]
    have hbit : ((r.val % 2 + c.val % 2 + boolBit (B ⟨r.val / 2, ha⟩ ⟨c.val / 2, hb⟩)) % 2 +
                 c.val % 2 + boolBit (B ⟨r.val / 2, ha⟩ ⟨c.val / 2, hb⟩)) % 2 = r.val % 2 := by omega
    rw [hbit]; omega

theorem blockFlipLS_val_inj (k : Nat) (hk : 0 < k) {B₁ B₂ : Fin k → Fin k → Bool}
    (h : (blockFlipLS k hk B₁).val = (blockFlipLS k hk B₂).val) : B₁ = B₂ := by
  funext a b
  have heq := congrArg Fin.val (congrFun (congrFun h ⟨2 * a.val, by omega⟩) ⟨2 * b.val, by omega⟩)
  simp only [blockFlipLS, blockFlipVal] at heq
  have ha2 : 2 * a.val / 2 = a.val := by omega
  have hb2 : 2 * b.val / 2 = b.val := by omega
  have ham : 2 * a.val % 2 = 0 := by omega
  have hbm : 2 * b.val % 2 = 0 := by omega
  simp only [ha2, hb2, ham, hbm, Nat.zero_add] at heq
  have hmod := congrArg (· % 2) heq
  simp only [mod2_two_mul_add_mod2] at hmod
  unfold boolBit at hmod
  cases h1 : B₁ a b <;> cases h2 : B₂ a b <;> simp_all

-- ============================================================================
-- Latin Square Graph L_3(m) and Proof that It Is Primitive SRG(m^2, 3(m-1), m, 6)
-- ============================================================================

def lsGraphAdj {m : Nat} (hm : 0 < m) (L : LatinSquare m) (u v : Fin (m * m)) : Bool :=
  let r1 := idxRow hm u
  let c1 := idxCol hm u
  let r2 := idxRow hm v
  let c2 := idxCol hm v
  (u != v) && ((r1 == r2) || (c1 == c2) || (L.val r1 c1 == L.val r2 c2))

def lsGraph {m : Nat} (hm : 0 < m) (L : LatinSquare m) : SimpleGraph (m * m) where
  adj := lsGraphAdj hm L
  symm := by
    intro u v
    unfold lsGraphAdj
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      have hne1 : (u != v) = true := bne_iff_ne.mpr huv
      have hne2 : (v != u) = true := bne_iff_ne.mpr hvu
      have hbc : ∀ (x y : Fin m), (x == y) = (y == x) := fun x y => by
        by_cases h : x = y
        · subst h; simp
        · have h' : y ≠ x := Ne.symm h; simp [beq_false_of_ne h, beq_false_of_ne h']
      simp only [hne1, hne2, Bool.true_and, hbc]
  loopless := by
    intro u; simp [lsGraphAdj]

theorem lsGraph_adj_pairIdx {m : Nat} (hm : 0 < m) (L : LatinSquare m) (r1 c1 r2 c2 : Fin m) :
    (lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r2 c2) = true ↔
    (r1 ≠ r2 ∨ c1 ≠ c2) ∧ (r1 = r2 ∨ c1 = c2 ∨ L.val r1 c1 = L.val r2 c2) := by
  unfold lsGraph lsGraphAdj
  simp only [idxRow_pairIdx, idxCol_pairIdx, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hne, hor⟩
    refine ⟨?_, ?_⟩
    · by_cases hr : r1 = r2
      · right; intro hc; exact hne (by subst hr; subst hc; rfl)
      · exact Or.inl hr
    · rcases hor with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · rintro ⟨hne, hor⟩
    refine ⟨?_, ?_⟩
    · intro heq
      rcases pairIdx_inj hm heq with ⟨hr, hc⟩
      rcases hne with h | h <;> exact h (by assumption)
    · rcases hor with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

-- Helper: count of a 6-element distinct set of witnesses inside Fin m x Fin m
theorem countFin_ls_deg {m : Nat} (hm : 0 < m) (L : LatinSquare m) (u : Fin (m * m)) :
    countFin (fun v => (lsGraph hm L).adj u v) = 3 * (m - 1) := by
  obtain ⟨r, c, rfl⟩ : ∃ r c, u = pairIdx r c := ⟨idxRow hm u, idxCol hm u, (pairIdx_idxRow_idxCol hm u).symm⟩
  unfold countFin
  rw [sumFinNat_prod hm]
  have hrow : ∀ r' : Fin m,
      sumFinNat (fun c' : Fin m => if (lsGraph hm L).adj (pairIdx r c) (pairIdx r' c') then 1 else 0) =
      if r' = r then m - 1 else 2 := by
    intro r'
    by_cases hr : r' = r
    · subst hr
      have hpt : ∀ c' : Fin m,
          (if (lsGraph hm L).adj (pairIdx r' c) (pairIdx r' c') = true then 1 else 0) = if c' ≠ c then 1 else 0 := by
        intro c'
        by_cases hc : c' = c
        · subst hc; simp [lsGraph_adj_pairIdx]
        · have hne : c ≠ c' := Ne.symm hc
          have hadj : (lsGraph hm L).adj (pairIdx r' c) (pairIdx r' c') = true :=
            (lsGraph_adj_pairIdx hm L r' c r' c').mpr ⟨Or.inr hne, Or.inl rfl⟩
          simp [hadj, hc]
      rw [sumFinNat_congr hpt, sumFinNat_count_ne c]; simp
    · let c2 := L.rowInv r' (L.val r c)
      have hcne : c ≠ c2 := by
        intro heq
        have hval : L.val r' c = L.val r c := by
          have h1 := L.val_rowInv r' (L.val r c)
          change L.val r' c2 = L.val r c at h1
          rwa [← heq] at h1
        exact hr (L.col_inj hval)
      have hpt : ∀ c' : Fin m,
          (if (lsGraph hm L).adj (pairIdx r c) (pairIdx r' c') = true then 1 else 0) =
          (if c = c' then 1 else 0) + (if c2 = c' then 1 else 0) := by
        intro c'
        by_cases h1 : c = c'
        · subst h1
          have h2 : c2 ≠ c := Ne.symm hcne
          have hadj : (lsGraph hm L).adj (pairIdx r c) (pairIdx r' c) = true :=
            (lsGraph_adj_pairIdx hm L r c r' c).mpr ⟨Or.inl (Ne.symm hr), Or.inr (Or.inl rfl)⟩
          simp [hadj, h2]
        · by_cases h2 : c2 = c'
          · subst h2
            have hadj : (lsGraph hm L).adj (pairIdx r c) (pairIdx r' c2) = true :=
              (lsGraph_adj_pairIdx hm L r c r' c2).mpr ⟨Or.inl (Ne.symm hr), Or.inr (Or.inr (L.val_rowInv r' _).symm)⟩
            simp [hadj, h1]
          · have hnot : (lsGraph hm L).adj (pairIdx r c) (pairIdx r' c') = false := by
              cases ha : (lsGraph hm L).adj (pairIdx r c) (pairIdx r' c')
              · rfl
              · rw [lsGraph_adj_pairIdx] at ha
                rcases ha.2 with hreq | hceq | hseq
                · exact absurd hreq.symm hr
                · exact absurd hceq h1
                · have : c2 = c' := by dsimp [c2]; rw [hseq, L.rowInv_val]
                  exact absurd this h2
            simp [hnot, h1, h2]
      rw [sumFinNat_congr hpt, sumFinNat_add, sumFinNat_delta_right, sumFinNat_delta_right]
      simp [hr]
  rw [sumFinNat_congr hrow]
  have hsplit : ∀ r' : Fin m, (if r' = r then m - 1 else 2) =
      (if r = r' then m - 1 else 0) + (if r' ≠ r then 2 else 0) := by
    intro r'; by_cases h : r' = r
    · subst h; simp
    · have h' : r ≠ r' := Ne.symm h; simp [h, h']
  rw [sumFinNat_congr hsplit, sumFinNat_add, sumFinNat_delta_right]
  have h2 : sumFinNat (fun r' : Fin m => if r' ≠ r then 2 else 0) = 2 * (m - 1) := by
    have hdup : ∀ r' : Fin m, (if r' ≠ r then 2 else 0) = (if r' ≠ r then 1 else 0) + (if r' ≠ r then 1 else 0) := by
      intro r'; split <;> rfl
    rw [sumFinNat_congr hdup, sumFinNat_add, sumFinNat_count_ne r]; omega
  rw [h2]; omega

-- Common neighbors of two ADJACENT vertices in lsGraph L = m (for any m >= 2)!
theorem countFin_ls_common_adj {m : Nat} (hm : 2 ≤ m) (L : LatinSquare m) (u v : Fin (m * m))
    (huv : (lsGraph (by omega : 0 < m) L).adj u v = true) :
    countFin (fun w => (lsGraph (by omega : 0 < m) L).adj u w && (lsGraph (by omega : 0 < m) L).adj w v) = m := by
  have hm0 : 0 < m := by omega
  obtain ⟨r1, c1, rfl⟩ : ∃ r1 c1, u = pairIdx r1 c1 := ⟨idxRow hm0 u, idxCol hm0 u, (pairIdx_idxRow_idxCol hm0 u).symm⟩
  obtain ⟨r2, c2, rfl⟩ : ∃ r2 c2, v = pairIdx r2 c2 := ⟨idxRow hm0 v, idxCol hm0 v, (pairIdx_idxRow_idxCol hm0 v).symm⟩
  rcases (lsGraph_adj_pairIdx hm0 L r1 c1 r2 c2).mp huv with ⟨hne, hor⟩
  unfold countFin
  rw [sumFinNat_prod hm0]
  have houter : sumFinNat (fun r' : Fin m => sumFinNat (fun c' : Fin m =>
      if ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r' c') (pairIdx r2 c2)) = true then 1 else 0)) =
      sumFinNat (fun r' : Fin m => sumFinNat (fun c' : Fin m =>
      if ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r2 c2) (pairIdx r' c')) = true then 1 else 0)) := by
    apply sumFinNat_congr; intro r'; apply sumFinNat_congr; intro c'
    rw [(lsGraph hm0 L).symm (pairIdx r' c') (pairIdx r2 c2)]
  rw [houter]
  rcases hor with hreq | hceq | hseq
  · -- Case 1: Same row (r1 = r2, c1 != c2)
    subst hreq
    have hcne : c1 ≠ c2 := hne.resolve_left (fun h => h rfl)
    have hsne : L.val r1 c1 ≠ L.val r1 c2 := fun h => hcne (L.row_inj h)
    let ra := L.colInv c1 (L.val r1 c2)
    let rb := L.colInv c2 (L.val r1 c1)
    have hra : ra ≠ r1 := by
      intro h; have h1 := L.val_colInv c1 (L.val r1 c2); change L.val ra c1 = L.val r1 c2 at h1
      rw [h] at h1; exact hsne h1
    have hrb : rb ≠ r1 := by
      intro h; have h1 := L.val_colInv c2 (L.val r1 c1); change L.val rb c2 = L.val r1 c1 at h1
      rw [h] at h1; exact hsne h1.symm
    have hrow : ∀ r' : Fin m,
        sumFinNat (fun c' : Fin m =>
          if ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r1 c2) (pairIdx r' c')) = true then 1 else 0) =
        (if r1 = r' then m - 2 else 0) + (if ra = r' then 1 else 0) + (if rb = r' then 1 else 0) := by
      intro r'
      by_cases hr : r' = r1
      · subst hr
        have h1 : ra ≠ r' := hra
        have h2 : rb ≠ r' := hrb
        simp only [↓reduceIte, h1, h2, Nat.add_zero]
        have hpt : ∀ c' : Fin m,
            (if ((lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r' c2) (pairIdx r' c')) = true then 1 else 0) =
            if c' ≠ c1 ∧ c' ≠ c2 then 1 else 0 := by
          intro c'
          by_cases hcc1 : c' = c1
          · subst hcc1; simp [lsGraph_adj_pairIdx]
          · by_cases hcc2 : c' = c2
            · subst hcc2; simp [lsGraph_adj_pairIdx]
            · have ha1 : (lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c') = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inr (Ne.symm hcc1), Or.inl rfl⟩
              have ha2 : (lsGraph hm0 L).adj (pairIdx r' c2) (pairIdx r' c') = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inr (Ne.symm hcc2), Or.inl rfl⟩
              simp [ha1, ha2, hcc1, hcc2]
        rw [sumFinNat_congr hpt, sumFinNat_count_ne2 c1 c2 hcne]
      · have hr1 : r1 ≠ r' := Ne.symm hr
        simp only [hr1, ↓reduceIte, Nat.zero_add]
        have hpt : ∀ c' : Fin m,
            (if ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r1 c2) (pairIdx r' c')) = true then 1 else 0) =
            (if c1 = c' then (if ra = r' then 1 else 0) else 0) + (if c2 = c' then (if rb = r' then 1 else 0) else 0) := by
          intro c'
          by_cases hcc1 : c1 = c'
          · subst hcc1
            have hcc2 : c2 ≠ c1 := Ne.symm hcne
            simp only [↓reduceIte, hcc2, Nat.add_zero]
            have ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c1) = true :=
              (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl hr1, Or.inr (Or.inl rfl)⟩
            by_cases hrar : ra = r'
            · subst hrar
              have ha2 : (lsGraph hm0 L).adj (pairIdx r1 c2) (pairIdx ra c1) = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl hr1, Or.inr (Or.inr (L.val_colInv c1 _).symm)⟩
              simp [ha1, ha2]
            · have ha2 : (lsGraph hm0 L).adj (pairIdx r1 c2) (pairIdx r' c1) = false := by
                cases h : (lsGraph hm0 L).adj (pairIdx r1 c2) (pairIdx r' c1)
                · rfl
                · rw [lsGraph_adj_pairIdx] at h
                  rcases h.2 with h1 | h2 | h3
                  · exact absurd h1 hr1
                  · exact absurd h2 hcc2
                  · exact absurd (by dsimp [ra]; rw [h3, L.colInv_val]) hrar
              simp [ha1, ha2, hrar]
          · by_cases hcc2 : c2 = c'
            · subst hcc2
              simp only [hcc1, ↓reduceIte, Nat.zero_add]
              have ha2 : (lsGraph hm0 L).adj (pairIdx r1 c2) (pairIdx r' c2) = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl hr1, Or.inr (Or.inl rfl)⟩
              by_cases hrbr : rb = r'
              · subst hrbr
                have ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx rb c2) = true :=
                  (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl hr1, Or.inr (Or.inr (L.val_colInv c2 _).symm)⟩
                simp [ha1, ha2]
              · have ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c2) = false := by
                  cases h : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c2)
                  · rfl
                  · rw [lsGraph_adj_pairIdx] at h
                    rcases h.2 with h1 | h2 | h3
                    · exact absurd h1 hr1
                    · exact absurd h2 hcc1
                    · exact absurd (by dsimp [rb]; rw [h3, L.colInv_val]) hrbr
                simp [ha1, ha2, hrbr]
            · simp only [hcc1, hcc2, ↓reduceIte, Nat.add_zero]
              have hnot : ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r1 c2) (pairIdx r' c')) = false := by
                cases ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c')
                · rfl
                · cases ha2 : (lsGraph hm0 L).adj (pairIdx r1 c2) (pairIdx r' c')
                  · rfl
                  · rw [lsGraph_adj_pairIdx] at ha1 ha2
                    have hs1 : L.val r1 c1 = L.val r' c' := by
                      rcases ha1.2 with h1 | h2 | h3
                      · exact absurd h1 hr1
                      · exact absurd h2 hcc1
                      · exact h3
                    have hs2 : L.val r1 c2 = L.val r' c' := by
                      rcases ha2.2 with h1 | h2 | h3
                      · exact absurd h1 hr1
                      · exact absurd h2 hcc2
                      · exact h3
                    exact absurd (hs1.trans hs2.symm) hsne
              simp [hnot]
        rw [sumFinNat_congr hpt, sumFinNat_add, sumFinNat_delta_right, sumFinNat_delta_right]
    rw [sumFinNat_congr hrow, sumFinNat_add, sumFinNat_add, sumFinNat_delta_right, sumFinNat_delta_right, sumFinNat_delta_right]
    omega
  · -- Case 2: Same column (c1 = c2, r1 != r2)
    subst hceq
    have hrne : r1 ≠ r2 := hne.resolve_right (fun h => h rfl)
    have hsne : L.val r1 c1 ≠ L.val r2 c1 := fun h => hrne (L.col_inj h)
    -- In row r1: 1 witness (r1, L.rowInv r1 (L.val r2 c1))
    -- In row r2: 1 witness (r2, L.rowInv r2 (L.val r1 c1))
    -- In each row r' != r1, r2: 1 witness (r', c1)
    let ca := L.rowInv r1 (L.val r2 c1)
    let cb := L.rowInv r2 (L.val r1 c1)
    have hca : ca ≠ c1 := by
      intro h; have h1 := L.val_rowInv r1 (L.val r2 c1); change L.val r1 ca = L.val r2 c1 at h1
      rw [h] at h1; exact hsne h1
    have hcb : cb ≠ c1 := by
      intro h; have h1 := L.val_rowInv r2 (L.val r1 c1); change L.val r2 cb = L.val r1 c1 at h1
      rw [h] at h1; exact hsne h1.symm
    have hrow : ∀ r' : Fin m,
        sumFinNat (fun c' : Fin m =>
          if ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r2 c1) (pairIdx r' c')) = true then 1 else 0) = 1 := by
      intro r'
      by_cases h1 : r' = r1
      · subst h1
        have hpt : ∀ c' : Fin m,
            (if ((lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r2 c1) (pairIdx r' c')) = true then 1 else 0) =
            if ca = c' then 1 else 0 := by
          intro c'
          by_cases hc : ca = c'
          · subst hc
            have ha1 : (lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' ca) = true :=
              (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inr (Ne.symm hca), Or.inl rfl⟩
            have ha2 : (lsGraph hm0 L).adj (pairIdx r2 c1) (pairIdx r' ca) = true :=
              (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl (Ne.symm hrne), Or.inr (Or.inr (L.val_rowInv r' _).symm)⟩
            simp [ha1, ha2]
          · have hnot : ((lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r2 c1) (pairIdx r' c')) = false := by
              cases ha1 : (lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c')
              · rfl
              · cases ha2 : (lsGraph hm0 L).adj (pairIdx r2 c1) (pairIdx r' c')
                · rfl
                · rw [lsGraph_adj_pairIdx] at ha1 ha2
                  have hcc : c1 ≠ c' := ha1.1.resolve_left (fun h => h rfl)
                  rcases ha2.2 with hreq | hceq | hseq
                  · exact absurd hreq.symm hrne
                  · exact absurd hceq hcc
                  · exact absurd (by dsimp [ca]; rw [hseq, L.rowInv_val]) hc
            simp [hnot, hc]
        rw [sumFinNat_congr hpt, sumFinNat_delta_right]
      · by_cases h2 : r' = r2
        · subst h2
          have hpt : ∀ c' : Fin m,
              (if ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c')) = true then 1 else 0) =
              if cb = c' then 1 else 0 := by
            intro c'
            by_cases hc : cb = c'
            · subst hc
              have ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' cb) = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl hrne, Or.inr (Or.inr (L.val_rowInv r' _).symm)⟩
              have ha2 : (lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' cb) = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inr (Ne.symm hcb), Or.inl rfl⟩
              simp [ha1, ha2]
            · have hnot : ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c')) = false := by
                cases ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c')
                · rfl
                · cases ha2 : (lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c')
                  · rfl
                  · rw [lsGraph_adj_pairIdx] at ha1 ha2
                    have hcc : c1 ≠ c' := ha2.1.resolve_left (fun h => h rfl)
                    rcases ha1.2 with hreq | hceq | hseq
                    · exact absurd hreq hrne
                    · exact absurd hceq hcc
                    · exact absurd (by dsimp [cb]; rw [hseq, L.rowInv_val]) hc
              simp [hnot, hc]
          rw [sumFinNat_congr hpt, sumFinNat_delta_right]
        · have hpt : ∀ c' : Fin m,
              (if ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r2 c1) (pairIdx r' c')) = true then 1 else 0) =
              if c1 = c' then 1 else 0 := by
            intro c'
            by_cases hc : c1 = c'
            · subst hc
              have ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c1) = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl (Ne.symm h1), Or.inr (Or.inl rfl)⟩
              have ha2 : (lsGraph hm0 L).adj (pairIdx r2 c1) (pairIdx r' c1) = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl (Ne.symm h2), Or.inr (Or.inl rfl)⟩
              simp [ha1, ha2]
            · have hnot : ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r2 c1) (pairIdx r' c')) = false := by
                cases ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c')
                · rfl
                · cases ha2 : (lsGraph hm0 L).adj (pairIdx r2 c1) (pairIdx r' c')
                  · rfl
                  · rw [lsGraph_adj_pairIdx] at ha1 ha2
                    have hs1 : L.val r1 c1 = L.val r' c' := by
                      rcases ha1.2 with hr | hcc | hs
                      · exact absurd hr.symm h1
                      · exact absurd hcc hc
                      · exact hs
                    have hs2 : L.val r2 c1 = L.val r' c' := by
                      rcases ha2.2 with hr | hcc | hs
                      · exact absurd hr.symm h2
                      · exact absurd hcc hc
                      · exact hs
                    exact absurd (hs1.trans hs2.symm) hsne
              simp [hnot, hc]
          rw [sumFinNat_congr hpt, sumFinNat_delta_right]
    rw [sumFinNat_congr hrow, sumFinNat_const, Nat.mul_one]
  · -- Case 3: Same symbol (L.val r1 c1 = L.val r2 c2, r1 != r2, c1 != c2)
    have hrne : r1 ≠ r2 := by
      intro h; subst h; have := L.row_inj hseq
      exact (hne.resolve_left (fun h => h rfl)) this
    have hcne : c1 ≠ c2 := by
      intro h; subst h; exact hrne (L.col_inj hseq)
    -- In row r1: 1 witness (r1, c2)
    -- In row r2: 1 witness (r2, c1)
    -- In each row r' != r1, r2: 1 witness (r', L.rowInv r' (L.val r1 c1))
    have hrow : ∀ r' : Fin m,
        sumFinNat (fun c' : Fin m =>
          if ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r2 c2) (pairIdx r' c')) = true then 1 else 0) = 1 := by
      intro r'
      by_cases h1 : r' = r1
      · subst h1
        have hpt : ∀ c' : Fin m,
            (if ((lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r2 c2) (pairIdx r' c')) = true then 1 else 0) =
            if c2 = c' then 1 else 0 := by
          intro c'
          by_cases hc : c2 = c'
          · subst hc
            have ha1 : (lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c2) = true :=
              (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inr hcne, Or.inl rfl⟩
            have ha2 : (lsGraph hm0 L).adj (pairIdx r2 c2) (pairIdx r' c2) = true :=
              (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl (Ne.symm hrne), Or.inr (Or.inl rfl)⟩
            simp [ha1, ha2]
          · have hnot : ((lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r2 c2) (pairIdx r' c')) = false := by
              cases ha1 : (lsGraph hm0 L).adj (pairIdx r' c1) (pairIdx r' c')
              · rfl
              · cases ha2 : (lsGraph hm0 L).adj (pairIdx r2 c2) (pairIdx r' c')
                · rfl
                · rw [lsGraph_adj_pairIdx] at ha1 ha2
                  have hcc1 : c1 ≠ c' := ha1.1.resolve_left (fun h => h rfl)
                  rcases ha2.2 with hr | hcc2 | hs
                  · exact absurd hr.symm hrne
                  · exact absurd hcc2 hc
                  · exact absurd (L.row_inj (hseq.trans hs)) hcc1
            simp [hnot, hc]
        rw [sumFinNat_congr hpt, sumFinNat_delta_right]
      · by_cases h2 : r' = r2
        · subst h2
          have hpt : ∀ c' : Fin m,
              (if ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r' c2) (pairIdx r' c')) = true then 1 else 0) =
              if c1 = c' then 1 else 0 := by
            intro c'
            by_cases hc : c1 = c'
            · subst hc
              have ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c1) = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl hrne, Or.inr (Or.inl rfl)⟩
              have ha2 : (lsGraph hm0 L).adj (pairIdx r' c2) (pairIdx r' c1) = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inr (Ne.symm hcne), Or.inl rfl⟩
              simp [ha1, ha2]
            · have hnot : ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r' c2) (pairIdx r' c')) = false := by
                cases ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c')
                · rfl
                · cases ha2 : (lsGraph hm0 L).adj (pairIdx r' c2) (pairIdx r' c')
                  · rfl
                  · rw [lsGraph_adj_pairIdx] at ha1 ha2
                    have hcc2 : c2 ≠ c' := ha2.1.resolve_left (fun h => h rfl)
                    rcases ha1.2 with hr | hcc1 | hs
                    · exact absurd hr hrne
                    · exact absurd hcc1 hc
                    · exact absurd (L.row_inj (hseq.symm.trans hs)) hcc2
              simp [hnot, hc]
          rw [sumFinNat_congr hpt, sumFinNat_delta_right]
        · let cs := L.rowInv r' (L.val r1 c1)
          have hpt : ∀ c' : Fin m,
              (if ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r2 c2) (pairIdx r' c')) = true then 1 else 0) =
              if cs = c' then 1 else 0 := by
            intro c'
            by_cases hc : cs = c'
            · subst hc
              have ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' cs) = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl (Ne.symm h1), Or.inr (Or.inr (L.val_rowInv r' _).symm)⟩
              have ha2 : (lsGraph hm0 L).adj (pairIdx r2 c2) (pairIdx r' cs) = true :=
                (lsGraph_adj_pairIdx hm0 L _ _ _ _).mpr ⟨Or.inl (Ne.symm h2), Or.inr (Or.inr (hseq.symm.trans (L.val_rowInv r' _).symm))⟩
              simp [ha1, ha2]
            · have hnot : ((lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm0 L).adj (pairIdx r2 c2) (pairIdx r' c')) = false := by
                cases ha1 : (lsGraph hm0 L).adj (pairIdx r1 c1) (pairIdx r' c')
                · rfl
                · cases ha2 : (lsGraph hm0 L).adj (pairIdx r2 c2) (pairIdx r' c')
                  · rfl
                  · rw [lsGraph_adj_pairIdx] at ha1 ha2
                    rcases ha1.2 with hr1 | hc1 | hs1
                    · exact absurd hr1.symm h1
                    · rcases ha2.2 with hr2 | hc2 | hs2
                      · exact absurd hr2.symm h2
                      · exact absurd (hc1.trans hc2.symm) hcne
                      · exact absurd (by dsimp [cs]; rw [hseq, hs2, L.rowInv_val]) hc
                    · exact absurd (by dsimp [cs]; rw [hs1, L.rowInv_val]) hc
              simp [hnot, hc]
          rw [sumFinNat_congr hpt, sumFinNat_delta_right]
    rw [sumFinNat_congr hrow, sumFinNat_const, Nat.mul_one]

-- Common neighbors of two NON-ADJACENT vertices in lsGraph L = 6!
theorem countFin_ls_common_nonadj {m : Nat} (hm : 0 < m) (L : LatinSquare m) (u v : Fin (m * m))
    (hne : u ≠ v) (hnon : (lsGraph hm L).adj u v = false) :
    countFin (fun w => (lsGraph hm L).adj u w && (lsGraph hm L).adj w v) = 6 := by
  obtain ⟨r1, c1, rfl⟩ : ∃ r1 c1, u = pairIdx r1 c1 := ⟨idxRow hm u, idxCol hm u, (pairIdx_idxRow_idxCol hm u).symm⟩
  obtain ⟨r2, c2, rfl⟩ : ∃ r2 c2, v = pairIdx r2 c2 := ⟨idxRow hm v, idxCol hm v, (pairIdx_idxRow_idxCol hm v).symm⟩
  have hrcne : r1 ≠ r2 ∨ c1 ≠ c2 := by
    by_cases h : r1 = r2
    · right; intro hc; exact hne (by rw [h, hc])
    · exact Or.inl h
  have hrne : r1 ≠ r2 := by
    intro h
    have := (lsGraph_adj_pairIdx hm L r1 c1 r2 c2).mpr ⟨hrcne, Or.inl h⟩
    rw [hnon] at this; cases this
  have hcne : c1 ≠ c2 := by
    intro h
    have := (lsGraph_adj_pairIdx hm L r1 c1 r2 c2).mpr ⟨hrcne, Or.inr (Or.inl h)⟩
    rw [hnon] at this; cases this
  have hsne : L.val r1 c1 ≠ L.val r2 c2 := by
    intro h
    have := (lsGraph_adj_pairIdx hm L r1 c1 r2 c2).mpr ⟨hrcne, Or.inr (Or.inr h)⟩
    rw [hnon] at this; cases this
  let c1s := L.rowInv r1 (L.val r2 c2)
  let c2s := L.rowInv r2 (L.val r1 c1)
  let r1s := L.colInv c1 (L.val r2 c2)
  let r2s := L.colInv c2 (L.val r1 c1)
  have hc2_ne_c1s : c2 ≠ c1s := by
    intro h; have h1 := L.val_rowInv r1 (L.val r2 c2); change L.val r1 c1s = L.val r2 c2 at h1
    rw [← h] at h1; exact hrne (L.col_inj h1)
  have hc1_ne_c2s : c1 ≠ c2s := by
    intro h; have h1 := L.val_rowInv r2 (L.val r1 c1); change L.val r2 c2s = L.val r1 c1 at h1
    rw [← h] at h1; exact hrne (L.col_inj h1).symm
  have hr1s_ne_r1 : r1s ≠ r1 := by
    intro h; have h1 := L.val_colInv c1 (L.val r2 c2); change L.val r1s c1 = L.val r2 c2 at h1
    rw [h] at h1; exact hsne h1
  have hr1s_ne_r2 : r1s ≠ r2 := by
    intro h; have h1 := L.val_colInv c1 (L.val r2 c2); change L.val r1s c1 = L.val r2 c2 at h1
    rw [h] at h1; exact hcne (L.row_inj h1)
  have hr2s_ne_r1 : r2s ≠ r1 := by
    intro h; have h1 := L.val_colInv c2 (L.val r1 c1); change L.val r2s c2 = L.val r1 c1 at h1
    rw [h] at h1; exact hcne (L.row_inj h1).symm
  have hr2s_ne_r2 : r2s ≠ r2 := by
    intro h; have h1 := L.val_colInv c2 (L.val r1 c1); change L.val r2s c2 = L.val r1 c1 at h1
    rw [h] at h1; exact hsne h1.symm
  unfold countFin
  rw [sumFinNat_prod hm]
  have houter : sumFinNat (fun r' : Fin m => sumFinNat (fun c' : Fin m =>
      if ((lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm L).adj (pairIdx r' c') (pairIdx r2 c2)) = true then 1 else 0)) =
      sumFinNat (fun r' : Fin m => sumFinNat (fun c' : Fin m =>
      if ((lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c')) = true then 1 else 0)) := by
    apply sumFinNat_congr; intro r'; apply sumFinNat_congr; intro c'
    rw [(lsGraph hm L).symm (pairIdx r' c') (pairIdx r2 c2)]
  rw [houter]
  have hrow : ∀ r' : Fin m,
      sumFinNat (fun c' : Fin m =>
        if ((lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c')) = true then 1 else 0) =
      (if r1 = r' then 2 else 0) + (if r2 = r' then 2 else 0) + (if r1s = r' then 1 else 0) + (if r2s = r' then 1 else 0) := by
    intro r'
    by_cases h1 : r' = r1
    · subst h1
      simp only [↓reduceIte, Ne.symm hrne, hr1s_ne_r1, hr2s_ne_r1, Nat.add_zero]
      have hpt : ∀ c' : Fin m,
          (if ((lsGraph hm L).adj (pairIdx r' c1) (pairIdx r' c') && (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c')) = true then 1 else 0) =
          (if c2 = c' then 1 else 0) + (if c1s = c' then 1 else 0) := by
        intro c'
        by_cases hc : c2 = c'
        · subst hc
          have ha1 : (lsGraph hm L).adj (pairIdx r' c1) (pairIdx r' c2) = true :=
            (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inr hcne, Or.inl rfl⟩
          have ha2 : (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c2) = true :=
            (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inl (Ne.symm hrne), Or.inr (Or.inl rfl)⟩
          simp [ha1, ha2, Ne.symm hc2_ne_c1s]
        · by_cases hcs : c1s = c'
          · subst hcs
            have hc1_ne : c1 ≠ c1s := by
              intro e; have h1 := L.val_rowInv r' (L.val r2 c2); change L.val r' c1s = L.val r2 c2 at h1
              rw [← e] at h1; exact hsne h1
            have ha1 : (lsGraph hm L).adj (pairIdx r' c1) (pairIdx r' c1s) = true :=
              (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inr hc1_ne, Or.inl rfl⟩
            have ha2 : (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c1s) = true :=
              (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inl (Ne.symm hrne), Or.inr (Or.inr (L.val_rowInv r' _).symm)⟩
            simp [ha1, ha2, hc]
          · have hnot : ((lsGraph hm L).adj (pairIdx r' c1) (pairIdx r' c') && (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c')) = false := by
              cases ha2 : (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c')
              · simp
              · rw [lsGraph_adj_pairIdx] at ha2
                rcases ha2.2 with hreq | hceq | hseq
                · exact absurd hreq.symm hrne
                · exact absurd hceq hc
                · exact absurd (by dsimp [c1s]; rw [hseq, L.rowInv_val]) hcs
            simp [hnot, hc, hcs]
      rw [sumFinNat_congr hpt, sumFinNat_add, sumFinNat_delta_right, sumFinNat_delta_right]
    · by_cases h2 : r' = r2
      · subst h2
        simp only [hrne, ↓reduceIte, hr1s_ne_r2, hr2s_ne_r2, Nat.zero_add, Nat.add_zero]
        have hpt : ∀ c' : Fin m,
            (if ((lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm L).adj (pairIdx r' c2) (pairIdx r' c')) = true then 1 else 0) =
            (if c1 = c' then 1 else 0) + (if c2s = c' then 1 else 0) := by
          intro c'
          by_cases hc : c1 = c'
          · subst hc
            have ha1 : (lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c1) = true :=
              (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inl hrne, Or.inr (Or.inl rfl)⟩
            have ha2 : (lsGraph hm L).adj (pairIdx r' c2) (pairIdx r' c1) = true :=
              (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inr (Ne.symm hcne), Or.inl rfl⟩
            simp [ha1, ha2, Ne.symm hc1_ne_c2s]
          · by_cases hcs : c2s = c'
            · subst hcs
              have hc2_ne : c2 ≠ c2s := by
                intro e; have h1 := L.val_rowInv r' (L.val r1 c1); change L.val r' c2s = L.val r1 c1 at h1
                rw [← e] at h1; exact hsne h1.symm
              have ha1 : (lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c2s) = true :=
                (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inl hrne, Or.inr (Or.inr (L.val_rowInv r' _).symm)⟩
              have ha2 : (lsGraph hm L).adj (pairIdx r' c2) (pairIdx r' c2s) = true :=
                (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inr hc2_ne, Or.inl rfl⟩
              simp [ha1, ha2, hc]
            · have hnot : ((lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm L).adj (pairIdx r' c2) (pairIdx r' c')) = false := by
                cases ha1 : (lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c')
                · rfl
                · rw [lsGraph_adj_pairIdx] at ha1
                  rcases ha1.2 with hreq | hceq | hseq
                  · exact absurd hreq hrne
                  · exact absurd hceq hc
                  · exact absurd (by dsimp [c2s]; rw [hseq, L.rowInv_val]) hcs
              simp [hnot, hc, hcs]
        rw [sumFinNat_congr hpt, sumFinNat_add, sumFinNat_delta_right, sumFinNat_delta_right]
      · simp only [Ne.symm h1, Ne.symm h2, ↓reduceIte, Nat.zero_add]
        have hpt : ∀ c' : Fin m,
            (if ((lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c')) = true then 1 else 0) =
            (if c1 = c' then (if r1s = r' then 1 else 0) else 0) + (if c2 = c' then (if r2s = r' then 1 else 0) else 0) := by
          intro c'
          by_cases hc1 : c1 = c'
          · subst hc1
            simp only [↓reduceIte, Ne.symm hcne, Nat.add_zero]
            have ha1 : (lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c1) = true :=
              (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inl (Ne.symm h1), Or.inr (Or.inl rfl)⟩
            by_cases hrs : r1s = r'
            · subst hrs
              have ha2 : (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r1s c1) = true :=
                (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inl (Ne.symm h2), Or.inr (Or.inr (L.val_colInv c1 _).symm)⟩
              simp [ha1, ha2]
            · have ha2 : (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c1) = false := by
                cases ha : (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c1)
                · rfl
                · rw [lsGraph_adj_pairIdx] at ha
                  rcases ha.2 with hr | hc | hs
                  · exact absurd hr.symm h2
                  · exact absurd hc.symm hcne
                  · exact absurd (by dsimp [r1s]; rw [hs, L.colInv_val]) hrs
              simp [ha1, ha2, hrs]
          · by_cases hc2 : c2 = c'
            · subst hc2
              simp only [hc1, ↓reduceIte, Nat.zero_add]
              have ha2 : (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c2) = true :=
                (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inl (Ne.symm h2), Or.inr (Or.inl rfl)⟩
              by_cases hrs : r2s = r'
              · subst hrs
                have ha1 : (lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r2s c2) = true :=
                  (lsGraph_adj_pairIdx hm L _ _ _ _).mpr ⟨Or.inl (Ne.symm h1), Or.inr (Or.inr (L.val_colInv c2 _).symm)⟩
                simp [ha1, ha2]
              · have ha1 : (lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c2) = false := by
                  cases ha : (lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c2)
                  · rfl
                  · rw [lsGraph_adj_pairIdx] at ha
                    rcases ha.2 with hr | hc | hs
                    · exact absurd hr.symm h1
                    · exact absurd hc hc1
                    · exact absurd (by dsimp [r2s]; rw [hs, L.colInv_val]) hrs
                simp [ha1, ha2, hrs]
            · simp only [hc1, hc2, ↓reduceIte, Nat.add_zero]
              have hnot : ((lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c') && (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c')) = false := by
                cases ha1 : (lsGraph hm L).adj (pairIdx r1 c1) (pairIdx r' c')
                · rfl
                · cases ha2 : (lsGraph hm L).adj (pairIdx r2 c2) (pairIdx r' c')
                  · rfl
                  · rw [lsGraph_adj_pairIdx] at ha1 ha2
                    have hs1 : L.val r1 c1 = L.val r' c' := by
                      rcases ha1.2 with hr | hc | hs
                      · exact absurd hr.symm h1
                      · exact absurd hc hc1
                      · exact hs
                    have hs2 : L.val r2 c2 = L.val r' c' := by
                      rcases ha2.2 with hr | hc | hs
                      · exact absurd hr.symm h2
                      · exact absurd hc hc2
                      · exact hs
                    exact absurd (hs1.trans hs2.symm) hsne
              simp [hnot]
        rw [sumFinNat_congr hpt, sumFinNat_add, sumFinNat_delta_right, sumFinNat_delta_right]
  rw [sumFinNat_congr hrow, sumFinNat_add, sumFinNat_add, sumFinNat_add,
      sumFinNat_delta_right, sumFinNat_delta_right, sumFinNat_delta_right, sumFinNat_delta_right]

theorem lsGraph_isPrimitiveSRG {m : Nat} (hm : 4 ≤ m) (L : LatinSquare m) :
    IsPrimitiveSRG (m * m) (3 * (m - 1)) m 6 (lsGraph (by omega : 0 < m) L) where
  srg := {
    deg := countFin_ls_deg (by omega) L
    common_adj := countFin_ls_common_adj (by omega) L
    common_nonadj := countFin_ls_common_nonadj (by omega) L
  }
  mu_pos := by omega
  mu_lt_k := by omega
  k_lt_pred := by
    have : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm
    omega

theorem lsGraph_all_spectral_moments_eq {m : Nat} (hm : 4 ≤ m) (L₁ L₂ : LatinSquare m) (p : Nat) :
    matTrace (matPow (adjMat (lsGraph (by omega : 0 < m) L₁)) p) =
    matTrace (matPow (adjMat (lsGraph (by omega : 0 < m) L₂)) p) :=
  srg_all_spectral_moments_eq (lsGraph_isPrimitiveSRG hm L₁).srg (lsGraph_isPrimitiveSRG hm L₂).srg p

-- ============================================================================
-- Section 4B: Clique Classification, Paratopy Bound, and Asymptotic Theorem
-- ============================================================================

-- Elementary Nodup subset length bound (zero Mathlib)
theorem erase_length_of_mem {α : Type} [BEq α] [LawfulBEq α] {x : α} {l : List α} (hx : x ∈ l) :
    (l.erase x).length + 1 = l.length := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax; simp [List.erase_cons_head]
    · have hne : (a == x) = false := beq_false_of_ne hax
      rw [List.erase_cons_tail (by simp [hne])]
      have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hax
        · exact hmem
      have := ih hxt
      simp only [List.length_cons]; omega

theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} {l : List α}
    (hne : y ≠ x) (hy : y ∈ l) : y ∈ l.erase x := by
  induction l with
  | nil => simp at hy
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax
      rw [List.erase_cons_head]
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact absurd rfl hne
      · exact hmem
    · have hb : (a == x) = false := beq_false_of_ne hax
      rw [List.erase_cons_tail (by simp [hb])]
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hmem)

theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact mem_erase_of_ne hne (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih hnd.2 hsub'
    have hlen := erase_length_of_mem ha
    simp only [List.length_cons]; omega

-- Three-way symmetric coordinate system for LatinSquare m
def lsCoord {m : Nat} (hm : 0 < m) (L : LatinSquare m) (t : Fin 3) (u : Fin (m * m)) : Fin m :=
  match t.val with
  | 0 => idxRow hm u
  | 1 => idxCol hm u
  | _ => L.val (idxRow hm u) (idxCol hm u)

theorem lsCoord_inj {m : Nat} (hm : 0 < m) (L : LatinSquare m) {t₁ t₂ : Fin 3} (ht : t₁ ≠ t₂)
    {u v : Fin (m * m)} (h1 : lsCoord hm L t₁ u = lsCoord hm L t₁ v)
    (h2 : lsCoord hm L t₂ u = lsCoord hm L t₂ v) : u = v := by
  obtain ⟨r1, c1, rfl⟩ : ∃ r1 c1, u = pairIdx r1 c1 := ⟨idxRow hm u, idxCol hm u, (pairIdx_idxRow_idxCol hm u).symm⟩
  obtain ⟨r2, c2, rfl⟩ : ∃ r2 c2, v = pairIdx r2 c2 := ⟨idxRow hm v, idxCol hm v, (pairIdx_idxRow_idxCol hm v).symm⟩
  rcases t₁ with ⟨v1, hv1⟩; rcases t₂ with ⟨v2, hv2⟩
  have hcases : (v1 = 0 ∨ v1 = 1 ∨ v1 = 2) ∧ (v2 = 0 ∨ v2 = 1 ∨ v2 = 2) := by omega
  rcases hcases with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
  · exact absurd rfl ht
  · simp only [lsCoord, idxRow_pairIdx, idxCol_pairIdx] at h1 h2; rw [h1, h2]
  · simp only [lsCoord, idxRow_pairIdx, idxCol_pairIdx] at h1 h2
    subst h1; rw [L.row_inj h2]
  · simp only [lsCoord, idxRow_pairIdx, idxCol_pairIdx] at h1 h2; rw [h1, h2]
  · exact absurd rfl ht
  · simp only [lsCoord, idxRow_pairIdx, idxCol_pairIdx] at h1 h2
    subst h1; rw [L.col_inj h2]
  · simp only [lsCoord, idxRow_pairIdx, idxCol_pairIdx] at h1 h2
    subst h2; rw [L.row_inj h1]
  · simp only [lsCoord, idxRow_pairIdx, idxCol_pairIdx] at h1 h2
    subst h2; rw [L.col_inj h1]
  · exact absurd rfl ht

theorem lsCoord_exists {m : Nat} (hm : 0 < m) (L : LatinSquare m) {t₁ t₂ : Fin 3} (ht : t₁ ≠ t₂)
    (a b : Fin m) : ∃ u : Fin (m * m), lsCoord hm L t₁ u = a ∧ lsCoord hm L t₂ u = b := by
  rcases t₁ with ⟨v1, hv1⟩; rcases t₂ with ⟨v2, hv2⟩
  have hcases : (v1 = 0 ∨ v1 = 1 ∨ v1 = 2) ∧ (v2 = 0 ∨ v2 = 1 ∨ v2 = 2) := by omega
  rcases hcases with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
  · exact absurd rfl ht
  · exact ⟨pairIdx a b, by simp [lsCoord, idxRow_pairIdx, idxCol_pairIdx]⟩
  · exact ⟨pairIdx a (L.rowInv a b), by simp [lsCoord, idxRow_pairIdx, idxCol_pairIdx, L.val_rowInv]⟩
  · exact ⟨pairIdx b a, by simp [lsCoord, idxRow_pairIdx, idxCol_pairIdx]⟩
  · exact absurd rfl ht
  · exact ⟨pairIdx (L.colInv a b) a, by simp [lsCoord, idxRow_pairIdx, idxCol_pairIdx, L.val_colInv]⟩
  · exact ⟨pairIdx b (L.rowInv b a), by simp [lsCoord, idxRow_pairIdx, idxCol_pairIdx, L.val_rowInv]⟩
  · exact ⟨pairIdx (L.colInv b a) b, by simp [lsCoord, idxRow_pairIdx, idxCol_pairIdx, L.val_colInv]⟩
  · exact absurd rfl ht

theorem lsGraph_adj_iff_lsCoord {m : Nat} (hm : 0 < m) (L : LatinSquare m) (u v : Fin (m * m)) :
    (lsGraph hm L).adj u v = true ↔ u ≠ v ∧ ∃ t : Fin 3, lsCoord hm L t u = lsCoord hm L t v := by
  unfold lsGraph lsGraphAdj
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hne, hor⟩
    refine ⟨hne, ?_⟩
    rcases hor with (h | h) | h
    · exact ⟨⟨0, by omega⟩, by simpa [lsCoord] using h⟩
    · exact ⟨⟨1, by omega⟩, by simpa [lsCoord] using h⟩
    · exact ⟨⟨2, by omega⟩, by simpa [lsCoord] using h⟩
  · rintro ⟨hne, t, ht⟩
    refine ⟨hne, ?_⟩
    rcases t with ⟨tv, htv⟩
    have : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl (Or.inl ht)
    · exact Or.inl (Or.inr ht)
    · exact Or.inr ht

-- Clique Classification Theorem for Latin Square Graphs (m >= 5):
-- Every clique of size >= 5 in L_3(m) is contained in a single row, column, or symbol class!
def IsClique {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true

theorem fin3_third (t0 t1 : Fin 3) (h : t0 ≠ t1) :
    ∃ t2 : Fin 3, t2 ≠ t0 ∧ t2 ≠ t1 ∧ ∀ t : Fin 3, t = t0 ∨ t = t1 ∨ t = t2 := by
  rcases t0 with ⟨a, ha⟩; rcases t1 with ⟨b, hb⟩
  have hne : a ≠ b := fun e => h (Fin.ext e)
  refine ⟨⟨3 - a - b, by omega⟩, ?_, ?_, ?_⟩
  · intro e; have := congrArg Fin.val e; dsimp at this; omega
  · intro e; have := congrArg Fin.val e; dsimp at this; omega
  · intro ⟨c, hc⟩
    by_cases h0 : c = a
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : c = b
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))

theorem lsGraph_clique_is_line {m : Nat} (hm : 0 < m) (L : LatinSquare m)
    (S : List (Fin (m * m))) (hcl : IsClique (lsGraph hm L) S) (hlen : 5 ≤ S.length) :
    ∃ (t : Fin 3) (a : Fin m), ∀ u ∈ S, lsCoord hm L t u = a := by
  -- Proof by contradiction: if S is not contained in any line, then S ⊆ [u, w, z, x*], so |S| <= 4!
  by_cases hex : ∃ (t : Fin 3) (a : Fin m), ∀ u ∈ S, lsCoord hm L t u = a
  · exact hex
  · exfalso
    -- Pick two distinct elements u, w ∈ S
    cases S with
    | nil => simp at hlen
    | cons u rest =>
      cases rest with
      | nil => simp at hlen
      | cons w rest2 =>
        have hnd := hcl.1
        rw [List.nodup_cons] at hnd
        have huw : u ≠ w := fun e => hnd.1 (e ▸ List.mem_cons_self ..)
        have hadj_uw : (lsGraph hm L).adj u w = true :=
          hcl.2 u (List.mem_cons_self ..) w (List.mem_cons_of_mem _ (List.mem_cons_self ..)) huw
        rcases (lsGraph_adj_iff_lsCoord hm L u w).mp hadj_uw with ⟨_, t0, ht0⟩
        -- Since ¬ hex, there exists z ∈ (u :: w :: rest2) with lsCoord t0 z != lsCoord t0 u
        have hnotline : ¬ ∀ x ∈ (u :: w :: rest2), lsCoord hm L t0 x = lsCoord hm L t0 u :=
          fun hall => hex ⟨t0, lsCoord hm L t0 u, hall⟩
        have hz_ex : ∃ z ∈ (u :: w :: rest2), lsCoord hm L t0 z ≠ lsCoord hm L t0 u := by
          apply Classical.byContradiction
          intro hno
          apply hnotline; intro x hx
          apply Classical.byContradiction
          intro hne; exact hno ⟨x, hx, hne⟩
        rcases hz_ex with ⟨z, hz_mem, hz_t0⟩
        have hzu : z ≠ u := fun e => hz_t0 (by rw [e])
        have hzw : z ≠ w := fun e => hz_t0 (by rw [e, ← ht0])
        have hadj_zu : (lsGraph hm L).adj z u = true :=
          hcl.2 z hz_mem u (List.mem_cons_self ..) hzu
        have hadj_zw : (lsGraph hm L).adj z w = true :=
          hcl.2 z hz_mem w (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hzw
        rcases (lsGraph_adj_iff_lsCoord hm L z u).mp hadj_zu with ⟨_, t1, ht1⟩
        have ht1_ne_t0 : t1 ≠ t0 := fun e => hz_t0 (e ▸ ht1)
        rcases fin3_third t0 t1 (Ne.symm ht1_ne_t0) with ⟨t2, ht2_ne_t0, ht2_ne_t1, ht_all⟩
        -- Show z shares t2 with w!
        have ht2_zw : lsCoord hm L t2 z = lsCoord hm L t2 w := by
          rcases (lsGraph_adj_iff_lsCoord hm L z w).mp hadj_zw with ⟨_, tz, htz⟩
          rcases ht_all tz with rfl | rfl | rfl
          · exact absurd (htz.trans ht0.symm) hz_t0
          · exact absurd (lsCoord_inj hm L (Ne.symm ht1_ne_t0) ht0 (ht1.symm.trans htz)) huw
          · exact htz
        -- Note u and w differ on t1 and t2
        have huw_t1 : lsCoord hm L t1 u ≠ lsCoord hm L t1 w := fun e =>
          huw (lsCoord_inj hm L (Ne.symm ht1_ne_t0) ht0 e)
        have huw_t2 : lsCoord hm L t2 u ≠ lsCoord hm L t2 w := fun e =>
          huw (lsCoord_inj hm L (Ne.symm ht2_ne_t0) ht0 e)
        -- Construct the unique 4th possible cell x* with (t0 -> z, t2 -> u)
        rcases lsCoord_exists hm L (Ne.symm ht2_ne_t0) (lsCoord hm L t0 z) (lsCoord hm L t2 u) with ⟨xstar, hx0, hx2⟩
        -- Prove EVERY x ∈ (u :: w :: rest2) belongs to [u, w, z, xstar]!
        have hsub : ∀ x ∈ (u :: w :: rest2), x ∈ [u, w, z, xstar] := by
          intro x hx
          by_cases hxz : x = z
          · subst hxz; simp
          · by_cases hxu : x = u
            · subst hxu; simp
            · by_cases hxw : x = w
              · subst hxw; simp
              · have hadj_xz : (lsGraph hm L).adj x z = true := hcl.2 x hx z hz_mem hxz
                have hadj_xu : (lsGraph hm L).adj x u = true := hcl.2 x hx u (List.mem_cons_self ..) hxu
                have hadj_xw : (lsGraph hm L).adj x w = true := hcl.2 x hx w (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hxw
                rcases (lsGraph_adj_iff_lsCoord hm L x z).mp hadj_xz with ⟨_, txz, htxz⟩
                rcases ht_all txz with rfl | rfl | rfl
                · -- x shares t0 with z => x != u in t0, so x shares t1 or t2 with u
                  rcases (lsGraph_adj_iff_lsCoord hm L x u).mp hadj_xu with ⟨_, txu, htxu⟩
                  rcases ht_all txu with rfl | rfl | rfl
                  · exact absurd (htxz.symm.trans htxu) hz_t0
                  · exact absurd (lsCoord_inj hm L (Ne.symm ht1_ne_t0) htxz (htxu.trans ht1.symm)) hxz
                  · have hxeq : x = xstar := lsCoord_inj hm L (Ne.symm ht2_ne_t0) (htxz.trans hx0.symm) (htxu.trans hx2.symm)
                    subst hxeq; simp
                · -- x shares t1 with z (= u) => x != w in t1, so x shares t0 or t2 with w
                  rcases (lsGraph_adj_iff_lsCoord hm L x w).mp hadj_xw with ⟨_, txw, htxw⟩
                  rcases ht_all txw with rfl | rfl | rfl
                  · exact absurd (lsCoord_inj hm L (Ne.symm ht1_ne_t0) (htxw.trans ht0.symm) (htxz.trans ht1)) hxu
                  · exact absurd ((ht1.symm.trans htxz.symm).trans htxw) huw_t1
                  · exact absurd (lsCoord_inj hm L ht2_ne_t1 (htxw.trans ht2_zw.symm) htxz) hxz
                · -- x shares t2 with z (= w) => x != u in t2, so x shares t0 or t1 with u
                  rcases (lsGraph_adj_iff_lsCoord hm L x u).mp hadj_xu with ⟨_, txu, htxu⟩
                  rcases ht_all txu with rfl | rfl | rfl
                  · exact absurd (lsCoord_inj hm L (Ne.symm ht2_ne_t0) (htxu.trans ht0) (htxz.trans ht2_zw)) hxw
                  · exact absurd (lsCoord_inj hm L (Ne.symm ht2_ne_t1) (htxu.trans ht1.symm) htxz) hxz
                  · exact absurd (htxu.symm.trans (htxz.trans ht2_zw)) huw_t2
        have hle := length_le_of_nodup_subset hcl.1 hsub
        simp only [List.length_cons, List.length_nil] at hle hlen
        omega

-- Explicit line list in L_3(m): all m vertices with lsCoord t u = a
def lineList {m : Nat} (hm : 0 < m) (L : LatinSquare m) (t : Fin 3) (a : Fin m) : List (Fin (m * m)) :=
  match t.val with
  | 0 => (List.finRange m).map (fun c => pairIdx a c)
  | 1 => (List.finRange m).map (fun r => pairIdx r a)
  | _ => (List.finRange m).map (fun r => pairIdx r (L.rowInv r a))

theorem lineList_length {m : Nat} (hm : 0 < m) (L : LatinSquare m) (t : Fin 3) (a : Fin m) :
    (lineList hm L t a).length = m := by
  rcases t with ⟨tv, htv⟩
  have : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [lineList]

theorem lineList_nodup {m : Nat} (hm : 0 < m) (L : LatinSquare m) (t : Fin 3) (a : Fin m) :
    (lineList hm L t a).Nodup := by
  rcases t with ⟨tv, htv⟩
  have : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
  rcases this with rfl | rfl | rfl <;> unfold lineList
  · exact nodup_map_of_inj (fun c1 c2 h => (pairIdx_inj hm h).2) (List.nodup_finRange m)
  · exact nodup_map_of_inj (fun r1 r2 h => (pairIdx_inj hm h).1) (List.nodup_finRange m)
  · exact nodup_map_of_inj (fun r1 r2 h => (pairIdx_inj hm h).1) (List.nodup_finRange m)

theorem mem_lineList_iff {m : Nat} (hm : 0 < m) (L : LatinSquare m) (t : Fin 3) (a : Fin m) (u : Fin (m * m)) :
    u ∈ lineList hm L t a ↔ lsCoord hm L t u = a := by
  obtain ⟨r, c, rfl⟩ : ∃ r c, u = pairIdx r c := ⟨idxRow hm u, idxCol hm u, (pairIdx_idxRow_idxCol hm u).symm⟩
  rcases t with ⟨tv, htv⟩
  have : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp only [lineList, lsCoord, idxRow_pairIdx, idxCol_pairIdx, List.mem_map, List.mem_finRange, true_and]
  · constructor
    · rintro ⟨c', h⟩; exact (pairIdx_inj hm h).1.symm
    · intro h; subst h; exact ⟨c, rfl⟩
  · constructor
    · rintro ⟨r', h⟩; exact (pairIdx_inj hm h).2.symm
    · intro h; subst h; exact ⟨r, rfl⟩
  · constructor
    · rintro ⟨r', h⟩
      rcases pairIdx_inj hm h with ⟨hr, hc⟩
      subst hr; subst hc; exact L.val_rowInv r' a
    · intro h
      refine ⟨r, ?_⟩
      rw [← h, L.rowInv_val]

theorem lineList_isClique {m : Nat} (hm : 0 < m) (L : LatinSquare m) (t : Fin 3) (a : Fin m) :
    IsClique (lsGraph hm L) (lineList hm L t a) := by
  refine ⟨lineList_nodup hm L t a, ?_⟩
  intro u hu v hv hne
  rw [lsGraph_adj_iff_lsCoord]
  refine ⟨hne, t, ?_⟩
  rw [(mem_lineList_iff hm L t a u).mp hu, (mem_lineList_iff hm L t a v).mp hv]

-- The 6 permutations of Fin 3 (S_3)
def perm3 (idx : Fin 6) (t : Fin 3) : Fin 3 :=
  match idx.val, t.val with
  | 0, 0 => ⟨0, by omega⟩ | 0, 1 => ⟨1, by omega⟩ | 0, _ => ⟨2, by omega⟩
  | 1, 0 => ⟨0, by omega⟩ | 1, 1 => ⟨2, by omega⟩ | 1, _ => ⟨1, by omega⟩
  | 2, 0 => ⟨1, by omega⟩ | 2, 1 => ⟨0, by omega⟩ | 2, _ => ⟨2, by omega⟩
  | 3, 0 => ⟨1, by omega⟩ | 3, 1 => ⟨2, by omega⟩ | 3, _ => ⟨0, by omega⟩
  | 4, 0 => ⟨2, by omega⟩ | 4, 1 => ⟨0, by omega⟩ | 4, _ => ⟨1, by omega⟩
  | _, 0 => ⟨2, by omega⟩ | _, 1 => ⟨1, by omega⟩ | _, _ => ⟨0, by omega⟩

theorem perm3_bijective_exists (f : Fin 3 → Fin 3) (hinj : ∀ a b, f a = f b → a = b) :
    ∃ idx : Fin 6, ∀ t : Fin 3, perm3 idx t = f t := by
  let f0 := f ⟨0, by omega⟩
  let f1 := f ⟨1, by omega⟩
  let f2 := f ⟨2, by omega⟩
  have h01 : f0.val ≠ f1.val := fun e => by
    have := hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext e); simp at this
  have h02 : f0.val ≠ f2.val := fun e => by
    have := hinj ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.ext e); simp at this
  have h12 : f1.val ≠ f2.val := fun e => by
    have := hinj ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ext e); simp at this
  have hf0 : f0.val = 0 ∨ f0.val = 1 ∨ f0.val = 2 := by omega
  have hf1 : f1.val = 0 ∨ f1.val = 1 ∨ f1.val = 2 := by omega
  have hf2 : f2.val = 0 ∨ f2.val = 1 ∨ f2.val = 2 := by omega
  have hmatch : ∀ (idx : Fin 6),
      (perm3 idx ⟨0, by omega⟩).val = f0.val →
      (perm3 idx ⟨1, by omega⟩).val = f1.val →
      (perm3 idx ⟨2, by omega⟩).val = f2.val →
      ∀ t : Fin 3, perm3 idx t = f t := by
    intro idx e0 e1 e2 ⟨tv, htv⟩
    have : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Fin.ext e0
    · exact Fin.ext e1
    · exact Fin.ext e2
  rcases hf0 with h0 | h0 | h0 <;> rcases hf1 with h1 | h1 | h1 <;> rcases hf2 with h2 | h2 | h2
  all_goals try omega
  · exact ⟨⟨0, by omega⟩, hmatch ⟨0, by omega⟩ (by simp [perm3, h0]) (by simp [perm3, h1]) (by simp [perm3, h2])⟩
  · exact ⟨⟨1, by omega⟩, hmatch ⟨1, by omega⟩ (by simp [perm3, h0]) (by simp [perm3, h1]) (by simp [perm3, h2])⟩
  · exact ⟨⟨2, by omega⟩, hmatch ⟨2, by omega⟩ (by simp [perm3, h0]) (by simp [perm3, h1]) (by simp [perm3, h2])⟩
  · exact ⟨⟨3, by omega⟩, hmatch ⟨3, by omega⟩ (by simp [perm3, h0]) (by simp [perm3, h1]) (by simp [perm3, h2])⟩
  · exact ⟨⟨4, by omega⟩, hmatch ⟨4, by omega⟩ (by simp [perm3, h0]) (by simp [perm3, h1]) (by simp [perm3, h2])⟩
  · exact ⟨⟨5, by omega⟩, hmatch ⟨5, by omega⟩ (by simp [perm3, h0]) (by simp [perm3, h1]) (by simp [perm3, h2])⟩

theorem perm3_surj (idx : Fin 6) (y : Fin 3) : ∃ t : Fin 3, perm3 idx t = y := by
  revert idx y; decide

theorem perm3_inj (idx : Fin 6) {t1 t2 : Fin 3} (h : perm3 idx t1 = perm3 idx t2) : t1 = t2 := by
  revert idx t1 t2 h; decide

-- Paratopy relation & Uniqueness Theorem!
def IsParatopic {m : Nat} (hm : 0 < m) (L₁ L₂ : LatinSquare m)
    (idx : Fin 6) (p0 p1 p2 : Fin m → Fin m) : Prop :=
  (∀ a b, p0 a = p0 b → a = b) ∧
  (∀ a b, p1 a = p1 b → a = b) ∧
  (∀ a b, p2 a = p2 b → a = b) ∧
  ∀ v : Fin (m * m), ∃ u : Fin (m * m),
    lsCoord hm L₂ (perm3 idx ⟨0, by omega⟩) v = p0 (lsCoord hm L₁ ⟨0, by omega⟩ u) ∧
    lsCoord hm L₂ (perm3 idx ⟨1, by omega⟩) v = p1 (lsCoord hm L₁ ⟨1, by omega⟩ u) ∧
    lsCoord hm L₂ (perm3 idx ⟨2, by omega⟩) v = p2 (lsCoord hm L₁ ⟨2, by omega⟩ u)

-- Key Theorem: Given L₁ and (idx, p0, p1, p2), there is AT MOST ONE Latin square L₂!
theorem isParatopic_unique {m : Nat} (hm : 0 < m) {L₁ L₂ L₂' : LatinSquare m}
    {idx : Fin 6} {p0 p1 p2 : Fin m → Fin m}
    (h1 : IsParatopic hm L₁ L₂ idx p0 p1 p2)
    (h2 : IsParatopic hm L₁ L₂' idx p0 p1 p2) : L₂.val = L₂'.val := by
  rcases h1 with ⟨hp0, hp1, hp2, hall1⟩
  rcases h2 with ⟨_, _, _, hall2⟩
  let pOf : Fin 3 → (Fin m → Fin m) := fun t => match t.val with | 0 => p0 | 1 => p1 | _ => p2
  have hpInj : ∀ t : Fin 3, ∀ a b, pOf t a = pOf t b → a = b := by
    intro ⟨tv, htv⟩ a b h
    have : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hp0 a b h
    · exact hp1 a b h
    · exact hp2 a b h
  have h1' : ∀ v, ∃ u, ∀ j : Fin 3, lsCoord hm L₂ (perm3 idx j) v = pOf j (lsCoord hm L₁ j u) := by
    intro v
    rcases hall1 v with ⟨u, e0, e1, e2⟩
    refine ⟨u, fun ⟨jv, hj⟩ => ?_⟩
    have : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  have h2' : ∀ v, ∃ u, ∀ j : Fin 3, lsCoord hm L₂' (perm3 idx j) v = pOf j (lsCoord hm L₁ j u) := by
    intro v
    rcases hall2 v with ⟨u, e0, e1, e2⟩
    refine ⟨u, fun ⟨jv, hj⟩ => ?_⟩
    have : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  rcases perm3_surj idx ⟨0, by omega⟩ with ⟨j0, hj0⟩
  rcases perm3_surj idx ⟨1, by omega⟩ with ⟨j1, hj1⟩
  rcases perm3_surj idx ⟨2, by omega⟩ with ⟨j2, hj2⟩
  have hj01 : j0 ≠ j1 := fun e => by rw [e, hj1] at hj0; simp at hj0
  funext r c
  let v := pairIdx r c
  rcases h1' v with ⟨u1, hu1⟩
  rcases h2' v with ⟨u2, hu2⟩
  have hcoord0 : lsCoord hm L₁ j0 u1 = lsCoord hm L₁ j0 u2 := by
    apply hpInj j0
    rw [← hu1 j0, ← hu2 j0, hj0]
    simp [lsCoord, v, idxRow_pairIdx]
  have hcoord1 : lsCoord hm L₁ j1 u1 = lsCoord hm L₁ j1 u2 := by
    apply hpInj j1
    rw [← hu1 j1, ← hu2 j1, hj1]
    simp [lsCoord, v, idxCol_pairIdx]
  have hu_eq : u1 = u2 := lsCoord_inj hm L₁ hj01 hcoord0 hcoord1
  have hcoord2 : lsCoord hm L₂ ⟨2, by omega⟩ v = lsCoord hm L₂' ⟨2, by omega⟩ v := by
    rw [← hj2, hu1 j2, hu2 j2, hu_eq]
  simpa [lsCoord, v, idxRow_pairIdx, idxCol_pairIdx] using hcoord2

-- Extract Paratopy from ANY GraphIso (lsGraph L₁) (lsGraph L₂) for m >= 5!
theorem lsGraph_iso_implies_paratopic {m : Nat} (hm : 5 ≤ m) (L₁ L₂ : LatinSquare m)
    (e : GraphIso (lsGraph (by omega : 0 < m) L₁) (lsGraph (by omega : 0 < m) L₂)) :
    ∃ (idx : Fin 6) (p0 p1 p2 : Fin m → Fin m),
      IsParatopic (by omega : 0 < m) L₁ L₂ idx p0 p1 p2 := by
  have hm0 : 0 < m := by omega
  -- Every line of L₁ maps under e.toFun to a clique of size m >= 5 in L₂, hence to a line of L₂!
  have himg : ∀ (t : Fin 3) (a : Fin m),
      ∃ (t' : Fin 3) (a' : Fin m), ∀ u : Fin (m * m), lsCoord hm0 L₁ t u = a → lsCoord hm0 L₂ t' (e.toFun u) = a' := by
    intro t a
    let S := (lineList hm0 L₁ t a).map e.toFun
    have hcl : IsClique (lsGraph hm0 L₂) S := by
      refine ⟨?_, ?_⟩
      · exact nodup_map_of_inj (fun x y h => by have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this)
          (lineList_nodup hm0 L₁ t a)
      · intro x hx y hy hxy
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
        have huv : u ≠ v := fun eq => hxy (congrArg e.toFun eq)
        rw [e.map_adj]
        exact (lineList_isClique hm0 L₁ t a).2 u hu v hv huv
    have hlen : 5 ≤ S.length := by
      simp only [S, List.length_map, lineList_length]; omega
    rcases lsGraph_clique_is_line hm0 L₂ S hcl hlen with ⟨t', a', hall⟩
    refine ⟨t', a', fun u hu => ?_⟩
    exact hall (e.toFun u) (List.mem_map.mpr ⟨u, (mem_lineList_iff hm0 L₁ t a u).mpr hu, rfl⟩)
  -- Choose τ(t, a) and π(t, a) via Classical.choose
  let τ : Fin 3 → Fin m → Fin 3 := fun t a => Classical.choose (himg t a)
  let π : Fin 3 → Fin m → Fin m := fun t a => Classical.choose (Classical.choose_spec (himg t a))
  have hspec : ∀ t a u, lsCoord hm0 L₁ t u = a → lsCoord hm0 L₂ (τ t a) (e.toFun u) = π t a :=
    fun t a => Classical.choose_spec (Classical.choose_spec (himg t a))
  -- Step 1: For fixed t, τ t a = τ t 0 for all a (disjoint lines in L₁ map to disjoint lines in L₂, so same family!)
  have hτ_const : ∀ (t : Fin 3) (a : Fin m), τ t a = τ t ⟨0, hm0⟩ := by
    intro t a
    by_cases ha : a = ⟨0, hm0⟩
    · rw [ha]
    · by_cases ht_eq : τ t a = τ t ⟨0, hm0⟩
      · exact ht_eq
      · exfalso
        -- If τ t a != τ t 0, then the two target lines in L₂ intersect at some vertex v!
        rcases lsCoord_exists hm0 L₂ ht_eq (π t a) (π t ⟨0, hm0⟩) with ⟨v, hv1, hv2⟩
        -- Count: every u in line (t, a) maps to a vertex with coord (τ t a) = π t a,
        -- and since line (t, a) has m elements, e.toFun maps line (t, a) ONTO line (τ t a, π t a)!
        -- Hence v = e.toFun u1 for some u1 in line (t, a), AND v = e.toFun u2 for some u2 in line (t, 0)!
        have hsurj : ∀ (t1 : Fin 3) (a1 : Fin m) (w : Fin (m * m)),
            lsCoord hm0 L₂ (τ t1 a1) w = π t1 a1 → lsCoord hm0 L₁ t1 (e.invFun w) = a1 := by
          intro t1 a1 w hw
          -- Suppose not: then w ∉ (lineList L₁ t1 a1).map e.toFun, yet w ∈ lineList L₂ (τ t1 a1) (π t1 a1)!
          -- Wait: (w :: (lineList L₁ t1 a1).map e.toFun) would be a Nodup list of length m + 1
          -- contained in lineList L₂ (τ t1 a1) (π t1 a1) of length m! Contradiction!
          by_cases hmem : w ∈ (lineList hm0 L₁ t1 a1).map e.toFun
          · rcases List.mem_map.mp hmem with ⟨u, hu, rfl⟩
            rw [e.left_inv]; exact (mem_lineList_iff hm0 L₁ t1 a1 u).mp hu
          · exfalso
            let S1 := w :: (lineList hm0 L₁ t1 a1).map e.toFun
            have hnd1 : S1.Nodup := by
              rw [List.nodup_cons]
              refine ⟨hmem, nodup_map_of_inj (fun x y h => by have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this)
                (lineList_nodup hm0 L₁ t1 a1)⟩
            have hsub1 : ∀ x ∈ S1, x ∈ lineList hm0 L₂ (τ t1 a1) (π t1 a1) := by
              intro x hx
              rw [mem_lineList_iff]
              rcases List.mem_cons.mp hx with rfl | hrest
              · exact hw
              · rcases List.mem_map.mp hrest with ⟨u, hu, rfl⟩
                exact hspec t1 a1 u ((mem_lineList_iff hm0 L₁ t1 a1 u).mp hu)
            have hle := length_le_of_nodup_subset hnd1 hsub1
            simp only [S1, List.length_cons, List.length_map, lineList_length] at hle
            omega
        have hu1 := hsurj t a v hv1
        have hu2 := hsurj t ⟨0, hm0⟩ v hv2
        exact ha (hu1.symm.trans hu2)
  -- Step 2: For each t, π t is injective!
  have hπ_inj : ∀ (t : Fin 3) (a b : Fin m), π t a = π t b → a = b := by
    intro t a b hab
    by_cases heq : a = b
    · exact heq
    · exfalso
      -- Both line (t, a) and line (t, b) map into the SAME line (τ t 0, π t b) of size m,
      -- yet they are disjoint of size m each -> 2*m <= m, contradiction!
      let S1 := (lineList hm0 L₁ t a).map e.toFun
      let S2 := (lineList hm0 L₁ t b).map e.toFun
      have hnd12 : (S1 ++ S2).Nodup := by
        rw [List.nodup_append]
        refine ⟨nodup_map_of_inj (fun x y h => by have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this) (lineList_nodup hm0 L₁ t a),
                nodup_map_of_inj (fun x y h => by have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this) (lineList_nodup hm0 L₁ t b), ?_⟩
        intro x hx y hy hxy
        subst hxy
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        rcases List.mem_map.mp hy with ⟨v, hv, hev⟩
        have huv : u = v := by have := congrArg e.invFun hev; rw [e.left_inv, e.left_inv] at this; exact this.symm
        subst huv
        exact heq (((mem_lineList_iff hm0 L₁ t a u).mp hu).symm.trans ((mem_lineList_iff hm0 L₁ t b u).mp hv))
      have hsub12 : ∀ x ∈ S1 ++ S2, x ∈ lineList hm0 L₂ (τ t ⟨0, hm0⟩) (π t b) := by
        intro x hx
        rw [mem_lineList_iff]
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases List.mem_map.mp hx1 with ⟨u, hu, rfl⟩
          have hs := hspec t a u ((mem_lineList_iff hm0 L₁ t a u).mp hu)
          rwa [hτ_const t a, hab] at hs
        · rcases List.mem_map.mp hx2 with ⟨u, hu, rfl⟩
          have hs := hspec t b u ((mem_lineList_iff hm0 L₁ t b u).mp hu)
          rwa [hτ_const t b] at hs
      have hle := length_le_of_nodup_subset hnd12 hsub12
      simp only [S1, S2, List.length_append, List.length_map, lineList_length] at hle
      omega
  -- Step 3: t ↦ τ t 0 is injective on Fin 3!
  have hτ_inj : ∀ t1 t2 : Fin 3, τ t1 ⟨0, hm0⟩ = τ t2 ⟨0, hm0⟩ → t1 = t2 := by
    intro t1 t2 ht
    by_cases h12 : t1 = t2
    · exact h12
    · exfalso
      -- Lines (t1, 0) and (t2, 0) intersect at some u0; hence π t1 0 = π t2 0!
      rcases lsCoord_exists hm0 L₁ h12 ⟨0, hm0⟩ ⟨0, hm0⟩ with ⟨u0, hu01, hu02⟩
      have hpi : π t1 ⟨0, hm0⟩ = π t2 ⟨0, hm0⟩ := by
        have s1 := hspec t1 ⟨0, hm0⟩ u0 hu01
        have s2 := hspec t2 ⟨0, hm0⟩ u0 hu02
        rw [ht] at s1; exact s1.symm.trans s2
      -- Now pick u1 with lsCoord t1 u1 = 0 and lsCoord t2 u1 = 1 (since m >= 5 >= 2!)
      rcases lsCoord_exists hm0 L₁ h12 ⟨0, hm0⟩ ⟨1, by omega⟩ with ⟨u1, hu11, hu12⟩
      have s1 := hspec t1 ⟨0, hm0⟩ u1 hu11
      have s2 := hspec t2 ⟨1, by omega⟩ u1 hu12
      rw [hτ_const t2 ⟨1, by omega⟩, ← ht] at s2
      have heq_pi : π t2 ⟨0, hm0⟩ = π t2 ⟨1, by omega⟩ := by rw [← hpi, ← s1, s2]
      have h01 : (⟨0, hm0⟩ : Fin m) = ⟨1, by omega⟩ := hπ_inj t2 _ _ heq_pi
      have := congrArg Fin.val h01; simp at this
  -- Step 4: Obtain idx : Fin 6 with perm3 idx t = τ t 0, and verify IsParatopic!
  rcases perm3_bijective_exists (fun t => τ t ⟨0, hm0⟩) hτ_inj with ⟨idx, hidx⟩
  refine ⟨idx, π ⟨0, by omega⟩, π ⟨1, by omega⟩, π ⟨2, by omega⟩,
          hπ_inj ⟨0, by omega⟩, hπ_inj ⟨1, by omega⟩, hπ_inj ⟨2, by omega⟩, ?_⟩
  intro v
  refine ⟨e.invFun v, ?_, ?_, ?_⟩
  · have := hspec ⟨0, by omega⟩ (lsCoord hm0 L₁ ⟨0, by omega⟩ (e.invFun v)) (e.invFun v) rfl
    rw [e.right_inv, hτ_const, ← hidx] at this; exact this
  · have := hspec ⟨1, by omega⟩ (lsCoord hm0 L₁ ⟨1, by omega⟩ (e.invFun v)) (e.invFun v) rfl
    rw [e.right_inv, hτ_const, ← hidx] at this; exact this
  · have := hspec ⟨2, by omega⟩ (lsCoord hm0 L₁ ⟨2, by omega⟩ (e.invFun v)) (e.invFun v) rfl
    rw [e.right_inv, hτ_const, ← hidx] at this; exact this

-- ============================================================================
-- Finite Enumeration Lists & Greedy Non-Isomorphic Subset Extraction
-- ============================================================================

-- Explicit Nodup list of ALL functions Fin a -> Fin b of length b^a!
def allFinFuns : (a b : Nat) → List (Fin a → Fin b)
  | 0, _ => [fun i => Fin.elim0 i]
  | a + 1, b => (List.finRange b).flatMap (fun v => (allFinFuns a b).map (fun g => finCons v g))

theorem allFinFuns_length (a b : Nat) : (allFinFuns a b).length = b ^ a := by
  induction a with
  | zero => simp [allFinFuns]
  | succ a ih =>
    simp only [allFinFuns]
    have hflat : ∀ (l : List (Fin b)),
        (l.flatMap (fun v => (allFinFuns a b).map (fun g => finCons v g))).length = l.length * (allFinFuns a b).length := by
      intro l
      induction l with
      | nil => simp
      | cons x t iht =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, iht]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat, List.length_finRange, ih, Nat.pow_succ, Nat.mul_comm]

theorem finCons_eq_self {a : Nat} {α : Type} (f : Fin (a + 1) → α) :
    finCons (f ⟨0, by omega⟩) (fun i => f ⟨i.val + 1, by omega⟩) = f := by
  funext ⟨iv, hi⟩
  unfold finCons
  by_cases h0 : iv = 0
  · subst h0; simp
  · simp only [h0, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega

theorem mem_allFinFuns (a b : Nat) (f : Fin a → Fin b) : f ∈ allFinFuns a b := by
  induction a with
  | zero =>
    simp only [allFinFuns, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ a ih =>
    simp only [allFinFuns, List.mem_flatMap, List.mem_map]
    refine ⟨f ⟨0, by omega⟩, List.mem_finRange _, fun i => f ⟨i.val + 1, by omega⟩, ih _, finCons_eq_self f⟩

-- Explicit Nodup list of ALL bit vectors Fin a -> Bool of length 2^a!
def allBitVecs : (a : Nat) → List (Fin a → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | a + 1 =>
    (allBitVecs a).map (fun g => finCons false g) ++ (allBitVecs a).map (fun g => finCons true g)

theorem allBitVecs_length (a : Nat) : (allBitVecs a).length = 2 ^ a := by
  induction a with
  | zero => simp [allBitVecs]
  | succ a ih =>
    simp only [allBitVecs, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

theorem finCons_inj {a : Nat} {α : Type} {v1 v2 : α} {g1 g2 : Fin a → α}
    (h : finCons v1 g1 = finCons v2 g2) : v1 = v2 ∧ g1 = g2 := by
  constructor
  · exact congrFun h ⟨0, by omega⟩
  · funext ⟨i, hi⟩
    have := congrFun h ⟨i + 1, by omega⟩
    simpa [finCons] using this

theorem allBitVecs_nodup (a : Nat) : (allBitVecs a).Nodup := by
  induction a with
  | zero => simp [allBitVecs]
  | succ a ih =>
    simp only [allBitVecs]
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (fun g1 g2 h => (finCons_inj h).2) ih,
            nodup_map_of_inj (fun g1 g2 h => (finCons_inj h).2) ih, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases List.mem_map.mp hx with ⟨g1, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨g2, _, heq⟩
    have hf := (finCons_inj heq).1
    cases hf

-- Convert Fin (k * k) -> Bool into Fin k -> Fin k -> Bool (injective!)
def vecToMat {k : Nat} (v : Fin (k * k) → Bool) : Fin k → Fin k → Bool :=
  fun a b => v (pairIdx a b)

theorem vecToMat_inj {k : Nat} (hk : 0 < k) {v1 v2 : Fin (k * k) → Bool}
    (h : vecToMat v1 = vecToMat v2) : v1 = v2 := by
  funext u
  have := congrFun (congrFun h (idxRow hk u)) (idxCol hk u)
  simpa [vecToMat, pairIdx_idxRow_idxCol] using this

-- List of ALL Paratopy tuples (Fin 6 x (Fin m -> Fin m)^3) of length 6 * (m^m)^3!
def allParatopies (m : Nat) : List (Fin 6 × (Fin m → Fin m) × (Fin m → Fin m) × (Fin m → Fin m)) :=
  (List.finRange 6).flatMap fun idx =>
    (allFinFuns m m).flatMap fun p0 =>
      (allFinFuns m m).flatMap fun p1 =>
        (allFinFuns m m).map fun p2 => (idx, p0, p1, p2)

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (hc : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hc a (List.mem_cons_self ..), ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem allParatopies_length (m : Nat) :
    (allParatopies m).length = 6 * ((m ^ m) ^ 3) := by
  unfold allParatopies
  rw [length_flatMap_const _ _ (m ^ m * (m ^ m * m ^ m))]
  · rw [List.length_finRange]
    have hpow : (m ^ m) ^ 3 = m ^ m * (m ^ m * m ^ m) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hpow]
  · intro idx _
    rw [length_flatMap_const _ _ (m ^ m * m ^ m)]
    · rw [allFinFuns_length]
    · intro p0 _
      rw [length_flatMap_const _ _ (m ^ m)]
      · rw [allFinFuns_length]
      · intro p1 _
        rw [List.length_map, allFinFuns_length]

theorem mem_allParatopies (m : Nat) (idx : Fin 6) (p0 p1 p2 : Fin m → Fin m) :
    (idx, p0, p1, p2) ∈ allParatopies m := by
  unfold allParatopies
  rw [List.mem_flatMap]; refine ⟨idx, List.mem_finRange _, ?_⟩
  rw [List.mem_flatMap]; refine ⟨p0, mem_allFinFuns m m p0, ?_⟩
  rw [List.mem_flatMap]; refine ⟨p1, mem_allFinFuns m m p1, ?_⟩
  rw [List.mem_map]; exact ⟨p2, mem_allFinFuns m m p2, rfl⟩

-- Classical DecidableEq / length bound for Nodup subset without requiring LawfulBEq!
theorem length_le_of_nodup_subset_classical {α : Type} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  have h1 : ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
    intro xs
    induction xs with
    | nil => intro ys _ _; simp
    | cons a t ih =>
      intro ys hnd' hsub'
      rw [List.nodup_cons] at hnd'
      have ha : a ∈ ys := hsub' a (List.mem_cons_self ..)
      rcases List.append_of_mem ha with ⟨pre, post, rfl⟩
      have hsub2 : ∀ x ∈ t, x ∈ pre ++ post := by
        intro x hx
        have hmem := hsub' x (List.mem_cons_of_mem _ hx)
        rw [List.mem_append, List.mem_cons] at hmem
        rw [List.mem_append]
        rcases hmem with hpre | rfl | hpost
        · exact Or.inl hpre
        · exact absurd hx hnd'.1
        · exact Or.inr hpost
      have hle := ih (pre ++ post) hnd'.2 hsub2
      simp only [List.length_cons, List.length_append] at hle ⊢
      omega
  exact h1 l₁ l₂ hnd hsub

-- Isomorphism class size bound: among any list of LatinSquares with pairwise distinct .val,
-- at most 6 * (m^m)^3 can be isomorphic to any fixed L₁ (for m >= 5)!
theorem lsGraph_isoClass_bound {m : Nat} (hm : 5 ≤ m) (L₁ : LatinSquare m)
    (xs : List (LatinSquare m)) (hnd : (xs.map LatinSquare.val).Nodup)
    (hall : ∀ L ∈ xs, Nonempty (GraphIso (lsGraph (by omega : 0 < m) L₁) (lsGraph (by omega : 0 < m) L))) :
    xs.length ≤ 6 * ((m ^ m) ^ 3) := by
  have hm0 : 0 < m := by omega
  let chooseP : LatinSquare m → Fin 6 × (Fin m → Fin m) × (Fin m → Fin m) × (Fin m → Fin m) :=
    fun L =>
      @dite _ (Nonempty (GraphIso (lsGraph hm0 L₁) (lsGraph hm0 L))) (Classical.propDecidable _)
        (fun h =>
          let ex := lsGraph_iso_implies_paratopic hm L₁ L (Classical.choice h)
          let idx := Classical.choose ex
          let ex1 := Classical.choose_spec ex
          let p0 := Classical.choose ex1
          let ex2 := Classical.choose_spec ex1
          let p1 := Classical.choose ex2
          let ex3 := Classical.choose_spec ex2
          let p2 := Classical.choose ex3
          (idx, p0, p1, p2))
        (fun _ => (⟨0, Nat.zero_lt_succ 5⟩, id, id, id))
  have hspecP : ∀ L ∈ xs,
      let (idx, p0, p1, p2) := chooseP L
      IsParatopic hm0 L₁ L idx p0 p1 p2 := by
    intro L hL
    have hne := hall L hL
    dsimp only [chooseP]
    simp only [hne, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (lsGraph_iso_implies_paratopic hm L₁ L (Classical.choice hne)))))
  have hndP : (xs.map chooseP).Nodup := by
    have hgen : ∀ (ys : List (LatinSquare m)),
        (ys.map LatinSquare.val).Nodup →
        (∀ L ∈ ys, let (idx, p0, p1, p2) := chooseP L; IsParatopic hm0 L₁ L idx p0 p1 p2) →
        (ys.map chooseP).Nodup := by
      intro ys hnd_y hsp_y
      induction ys with
      | nil => exact List.nodup_nil
      | cons a t ih =>
        rw [List.map_cons, List.nodup_cons] at hnd_y
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd_y.2 (fun L hL => hsp_y L (List.mem_cons_of_mem _ hL))⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hbt, heq⟩
        have ha := hsp_y a (List.mem_cons_self ..)
        have hb := hsp_y b (List.mem_cons_of_mem _ hbt)
        rcases hp : chooseP a with ⟨idx, p0, p1, p2⟩
        rw [hp] at ha
        rw [heq, hp] at hb
        have hval := isParatopic_unique hm0 hb ha
        exact hnd_y.1 (List.mem_map.mpr ⟨b, hbt, hval⟩)
    exact hgen xs hnd hspecP
  have hsubP : ∀ x ∈ xs.map chooseP, x ∈ allParatopies m := by
    intro x hx
    rcases x with ⟨idx, p0, p1, p2⟩
    exact mem_allParatopies m idx p0 p1 p2
  have hle := length_le_of_nodup_subset_classical hndP hsubP
  rw [List.length_map, allParatopies_length] at hle
  exact hle

-- Greedy extraction of pairwise non-related subset from ANY list with bounded class sizes!
theorem greedy_independent_subset {α : Type} (rel : α → α → Prop)
    (hrefl : ∀ x, rel x x) (hsymm : ∀ x y, rel x y → rel y x)
    (D : Nat) (xs : List α)
    (hbound : ∀ x ∈ xs, ∀ sub : List α, sub.Sublist xs → (∀ y ∈ sub, rel x y) → sub.length ≤ D) :
    ∃ S : List α, S.Sublist xs ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ rel x y) ∧
      xs.length ≤ D * S.length := by
  letI : ∀ x y, Decidable (rel x y) := fun x y => Classical.propDecidable (rel x y)
  suffices hstrong : ∀ (n : Nat) (ys : List α), ys.length ≤ n →
      (∀ x ∈ ys, ∀ sub : List α, sub.Sublist ys → (∀ y ∈ sub, rel x y) → sub.length ≤ D) →
      ∃ S : List α, S.Sublist ys ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ rel x y) ∧ ys.length ≤ D * S.length by
    exact hstrong xs.length xs (Nat.le_refl _) hbound
  intro n
  induction n with
  | zero =>
    intro ys hlen _
    cases ys with
    | nil => exact ⟨[], List.Sublist.slnil, by simp, by simp⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ys hlen hb
    cases ys with
    | nil => exact ⟨[], List.Sublist.slnil, by simp, by simp⟩
    | cons a rest =>
      let same := (a :: rest).filter (fun y => decide (rel a y))
      let diff := rest.filter (fun y => !decide (rel a y))
      have hsame_sub : same.Sublist (a :: rest) := List.filter_sublist
      have hsame_all : ∀ y ∈ same, rel a y := by
        intro y hy
        exact of_decide_eq_true (List.mem_filter.mp hy).2
      have hsame_le : same.length ≤ D := hb a (List.mem_cons_self ..) same hsame_sub hsame_all
      -- Partition (a :: rest) into same and diff
      have hpart : (a :: rest).length = same.length + diff.length := by
        have hhead : same = a :: rest.filter (fun y => decide (rel a y)) := by
          simp [same, hrefl a]
        rw [hhead, List.length_cons, List.length_cons]
        have hlen_split : ∀ (l : List α) (p : α → Bool),
            l.length = (l.filter p).length + (l.filter (fun y => !p y)).length := by
          intro l p
          induction l with
          | nil => simp
          | cons u t iht =>
            cases hp : p u <;> simp [hp] <;> omega
        have := hlen_split rest (fun y => decide (rel a y))
        change rest.length + 1 = (rest.filter (fun y => decide (rel a y))).length + 1 +
            (rest.filter (fun y => !decide (rel a y))).length
        omega
      have hdiff_sub : diff.Sublist rest := List.filter_sublist
      have hdiff_le_n : diff.length ≤ n := by
        have h1 : diff.length ≤ rest.length := hdiff_sub.length_le
        simp only [List.length_cons] at hlen; omega
      have hb_diff : ∀ x ∈ diff, ∀ sub : List α, sub.Sublist diff → (∀ y ∈ sub, rel x y) → sub.length ≤ D := by
        intro x hx sub hsub hall
        exact hb x (List.mem_cons_of_mem _ (hdiff_sub.subset hx)) sub
          (hsub.trans (hdiff_sub.trans (List.sublist_cons_self a rest))) hall
      rcases ih diff hdiff_le_n hb_diff with ⟨S', hS'sub, hS'ind, hS'len⟩
      refine ⟨a :: S', List.Sublist.cons_cons a (hS'sub.trans hdiff_sub), ?_, ?_⟩
      · intro x hx y hy hne
        rcases List.mem_cons.mp hx with rfl | hx'
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hne
          · have hmem := List.mem_filter.mp (hS'sub.subset hy')
            have hdec : decide (rel x y) = false := by cases h : decide (rel x y) <;> simp_all
            exact of_decide_eq_false hdec
        · rcases List.mem_cons.mp hy with rfl | hy'
          · have hmem := List.mem_filter.mp (hS'sub.subset hx')
            have hdec : decide (rel y x) = false := by cases h : decide (rel y x) <;> simp_all
            intro hrel; exact (of_decide_eq_false hdec) (hsymm x y hrel)
          · exact hS'ind x hx' y hy' hne
      · rw [hpart, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega

-- Helper: Nodup preserved by Sublist
theorem nodup_of_sublist {α : Type} {l₁ l₂ : List α} (hsub : l₁.Sublist l₂) (hnd : l₂.Nodup) : l₁.Nodup := by
  induction hsub with
  | slnil => exact List.nodup_nil
  | cons a _ ih =>
    rw [List.nodup_cons] at hnd
    exact ih hnd.2
  | cons_cons a hsub' ih =>
    rw [List.nodup_cons] at hnd ⊢
    exact ⟨fun hm => hnd.1 (hsub'.subset hm), ih hnd.2⟩

theorem sublist_map_preserve {α β : Type} (f : α → β) {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (l₁.map f).Sublist (l₂.map f) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih => exact List.Sublist.cons (f a) ih
  | cons_cons a _ ih => exact List.Sublist.cons_cons (f a) ih

-- Exponential Cospectral Fiber Lower Bound for EVERY k >= 3!
theorem nonIso_srg_exponential_fiber (k : Nat) (hk : 3 ≤ k) :
    let m := 2 * k
    ∃ S : List (LatinSquare m),
      S.Nodup ∧
      (∀ L ∈ S, IsPrimitiveSRG (m * m) (3 * (m - 1)) m 6 (lsGraph (by omega : 0 < m) L)) ∧
      (∀ L₁ ∈ S, ∀ L₂ ∈ S, ∀ p : Nat,
        matTrace (matPow (adjMat (lsGraph (by omega : 0 < m) L₁)) p) =
        matTrace (matPow (adjMat (lsGraph (by omega : 0 < m) L₂)) p)) ∧
      (∀ L₁ ∈ S, ∀ L₂ ∈ S, L₁ ≠ L₂ →
        ¬ Nonempty (GraphIso (lsGraph (by omega : 0 < m) L₁) (lsGraph (by omega : 0 < m) L₂))) ∧
      2 ^ (k * k) ≤ 6 * ((m ^ m) ^ 3) * S.length := by
  intro m
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have hm4 : 4 ≤ m := by omega
  have hm5 : 5 ≤ m := by omega
  let xs : List (LatinSquare m) := (allBitVecs (k * k)).map (fun v => blockFlipLS k hk0 (vecToMat v))
  have hxs_len : xs.length = 2 ^ (k * k) := by
    simp [xs, allBitVecs_length]
  have hxs_val_nodup : (xs.map LatinSquare.val).Nodup := by
    have hmap : xs.map LatinSquare.val = (allBitVecs (k * k)).map (fun v => (blockFlipLS k hk0 (vecToMat v)).val) := by
      simp [xs, List.map_map]
    rw [hmap]
    apply nodup_map_of_inj
    · intro v1 v2 h
      exact vecToMat_inj hk0 (blockFlipLS_val_inj k hk0 h)
    · exact allBitVecs_nodup (k * k)
  have hxs_nodup : xs.Nodup := by
    apply nodup_map_of_inj
    · intro v1 v2 h
      exact vecToMat_inj hk0 (blockFlipLS_val_inj k hk0 (congrArg LatinSquare.val h))
    · exact allBitVecs_nodup (k * k)
  let rel : LatinSquare m → LatinSquare m → Prop :=
    fun L₁ L₂ => Nonempty (GraphIso (lsGraph hm0 L₁) (lsGraph hm0 L₂))
  have hrefl : ∀ L, rel L L := fun L => ⟨⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  have hsymm : ∀ L₁ L₂, rel L₁ L₂ → rel L₂ L₁ := by
    rintro L₁ L₂ ⟨e⟩
    refine ⟨⟨e.invFun, e.toFun, e.right_inv, e.left_inv, ?_⟩⟩
    intro u v
    have := e.map_adj (e.invFun u) (e.invFun v)
    rw [e.right_inv, e.right_inv] at this
    exact this.symm
  have hbound : ∀ L₁ ∈ xs, ∀ sub : List (LatinSquare m), sub.Sublist xs →
      (∀ L₂ ∈ sub, rel L₁ L₂) → sub.length ≤ 6 * ((m ^ m) ^ 3) := by
    intro L₁ _ sub hsub hall
    have hnd_sub : (sub.map LatinSquare.val).Nodup :=
      nodup_of_sublist (sublist_map_preserve LatinSquare.val hsub) hxs_val_nodup
    exact lsGraph_isoClass_bound hm5 L₁ sub hnd_sub hall
  rcases greedy_independent_subset rel hrefl hsymm (6 * ((m ^ m) ^ 3)) xs hbound with ⟨S, hSsub, hSind, hSlen⟩
  refine ⟨S, nodup_of_sublist hSsub hxs_nodup, ?_, ?_, ?_, ?_⟩
  · intro L _; exact lsGraph_isPrimitiveSRG hm4 L
  · intro L₁ _ L₂ _ p; exact lsGraph_all_spectral_moments_eq hm4 L₁ L₂ p
  · intro L₁ h1 L₂ h2 hne; exact hSind L₁ h1 L₂ h2 hne
  · rw [← hxs_len]; exact hSlen

-- ============================================================================
-- Pure Nat Arithmetic: Exponential Fiber Crushes Polynomial Tuple Count
-- ============================================================================

theorem pow8_succ_le_two_mul (k : Nat) (hk : 12 ≤ k) : (k + 1) ^ 8 ≤ 2 * k ^ 8 := by
  have h1 : 12 * (k + 1) ≤ 13 * k := by omega
  have h2 : (12 * (k + 1)) ^ 8 ≤ (13 * k) ^ 8 := Nat.pow_le_pow_left h1 8
  rw [Nat.mul_pow, Nat.mul_pow] at h2
  have h13 : 13 ^ 8 ≤ 2 * 12 ^ 8 := by decide
  have h3 : 13 ^ 8 * k ^ 8 ≤ (2 * 12 ^ 8) * k ^ 8 := Nat.mul_le_mul_right _ h13
  have h4 : 12 ^ 8 * (k + 1) ^ 8 ≤ 12 ^ 8 * (2 * k ^ 8) := by
    calc 12 ^ 8 * (k + 1) ^ 8 ≤ 13 ^ 8 * k ^ 8 := h2
      _ ≤ (2 * 12 ^ 8) * k ^ 8 := h3
      _ = 12 ^ 8 * (2 * k ^ 8) := by rw [Nat.mul_comm 2 (12 ^ 8), Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 12 ^ 8)

theorem two_mul_pow8_le_pow2 (k : Nat) (hk : 55 ≤ k) : (2 * k) ^ 8 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h55 : k + 1 = 55
    · rw [h55]; decide
    · have hk55 : 55 ≤ k := by omega
      have hih := ih hk55
      have hstep : (k + 1) ^ 8 ≤ 2 * k ^ 8 := pow8_succ_le_two_mul k (by omega)
      calc (2 * (k + 1)) ^ 8
          = 2 ^ 8 * (k + 1) ^ 8 := Nat.mul_pow 2 (k + 1) 8
        _ ≤ 2 ^ 8 * (2 * k ^ 8) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (2 ^ 8 * k ^ 8) := by rw [Nat.mul_left_comm]
        _ = 2 * (2 * k) ^ 8 := by rw [Nat.mul_pow]
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem exp_beats_paratopy_poly (k : Nat) (hk : 55 ≤ k) :
    2 ^ k * (6 * ((2 * k) ^ (2 * k)) ^ 3) * (4 * (k + 1) ^ 2) ^ 4 ≤ 2 ^ (k * k) := by
  have h2k_pow : (2 * k) ^ (8 * k) ≤ 2 ^ (k * k) := by
    calc (2 * k) ^ (8 * k)
        = ((2 * k) ^ 8) ^ k := Nat.pow_mul (2 * k) 8 k
      _ ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left (two_mul_pow8_le_pow2 k hk) k
      _ = 2 ^ (k * k) := (Nat.pow_mul 2 k k).symm
  have h6 : 6 ≤ 2 * k := by omega
  have h4k : 4 * (k + 1) ^ 2 ≤ (2 * k) ^ 3 := by
    have h1 : k + 1 ≤ 2 * k := by omega
    have h2 : (k + 1) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : 4 * (k + 1) ^ 2 ≤ 4 * (2 * k) ^ 2 := Nat.mul_le_mul_left 4 h2
    have h4 : 4 * (2 * k) ^ 2 ≤ (2 * k) * (2 * k) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    calc 4 * (k + 1) ^ 2 ≤ (2 * k) * (2 * k) ^ 2 := Nat.le_trans h3 h4
      _ = (2 * k) ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have h4k4 : (4 * (k + 1) ^ 2) ^ 4 ≤ (2 * k) ^ 12 := by
    calc (4 * (k + 1) ^ 2) ^ 4
        ≤ ((2 * k) ^ 3) ^ 4 := Nat.pow_le_pow_left h4k 4
      _ = (2 * k) ^ 12 := (Nat.pow_mul (2 * k) 3 4).symm
  have h2pow : 2 ^ k ≤ (2 * k) ^ k := Nat.pow_le_pow_left (by omega : 2 ≤ 2 * k) k
  have hpar3 : ((2 * k) ^ (2 * k)) ^ 3 = (2 * k) ^ (6 * k) := by
    rw [← Nat.pow_mul]; congr 1; omega
  have hside : 2 ^ k * 6 * (4 * (k + 1) ^ 2) ^ 4 ≤ (2 * k) ^ (2 * k) := by
    calc 2 ^ k * 6 * (4 * (k + 1) ^ 2) ^ 4
        ≤ (2 * k) ^ k * (2 * k) * (2 * k) ^ 12 := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul h2pow h6
          · exact h4k4
      _ = (2 * k) ^ (k + 1 + 12) := by
          rw [← Nat.pow_succ, ← Nat.pow_add]
      _ ≤ (2 * k) ^ (2 * k) := Nat.pow_le_pow_right (by omega : 0 < 2 * k) (by omega : k + 1 + 12 ≤ 2 * k)
  calc 2 ^ k * (6 * ((2 * k) ^ (2 * k)) ^ 3) * (4 * (k + 1) ^ 2) ^ 4
      = (2 ^ k * 6 * (4 * (k + 1) ^ 2) ^ 4) * ((2 * k) ^ (2 * k)) ^ 3 := by
        rw [← Nat.mul_assoc (2 ^ k) 6, Nat.mul_right_comm (2 ^ k * 6)]
    _ ≤ (2 * k) ^ (2 * k) * (2 * k) ^ (6 * k) := by
        rw [hpar3]; exact Nat.mul_le_mul_right _ hside
    _ = (2 * k) ^ (2 * k + 6 * k) := (Nat.pow_add (2 * k) (2 * k) (6 * k)).symm
    _ = (2 * k) ^ (8 * k) := by congr 1; omega
    _ ≤ 2 ^ (k * k) := h2k_pow

-- Polynomial upper bound on feasible primitive SRG parameter tuples (v, d, lam, mu) with v <= N:
-- For any primitive SRG (v, d, lam, mu), 0 < v <= N, d < v, lam < v, mu < v,
-- so the total number of distinct parameter tuples with v <= N is at most N^4 (in fact <= N^3
-- because mu is uniquely determined by d*(d - lam - 1) = mu*(v - d - 1))!
def allParamTuples4 (N : Nat) : List (Fin N × Fin N × Fin N × Fin N) :=
  (List.finRange N).flatMap fun v =>
    (List.finRange N).flatMap fun d =>
      (List.finRange N).flatMap fun l =>
        (List.finRange N).map fun mu => (v, d, l, mu)

theorem allParamTuples4_length (N : Nat) : (allParamTuples4 N).length = N ^ 4 := by
  unfold allParamTuples4
  rw [length_flatMap_const _ _ (N * (N * N))]
  · rw [List.length_finRange]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  · intro v _
    rw [length_flatMap_const _ _ (N * N)]
    · rw [List.length_finRange]
    · intro d _
      rw [length_flatMap_const _ _ N]
      · rw [List.length_finRange]
      · intro l _; rw [List.length_map, List.length_finRange]

-- Every valid primitive SRG parameter tuple (v, d, lam, mu) with 1 <= v <= N maps injectively
-- into allParamTuples4 N (via (v - 1, d, lam, mu)), so ANY duplicate-free list of primitive SRG
-- parameter tuples of order <= N has length <= N^4!
def ValidSRGTuple (N : Nat) (t : Nat × Nat × Nat × Nat) : Prop :=
  let (v, d, lam, mu) := t
  1 ≤ v ∧ v ≤ N ∧ d < v ∧ lam < v ∧ mu < v

theorem srg_param_tuples_le_pow4 (N : Nat) (T : List (Nat × Nat × Nat × Nat))
    (hnd : T.Nodup) (hvalid : ∀ t ∈ T, ValidSRGTuple N t) :
    T.length ≤ N ^ 4 := by
  by_cases hN : N = 0
  · subst hN
    cases T with
    | nil => simp
    | cons t _ =>
      have hv := hvalid t (List.mem_cons_self ..)
      rcases t with ⟨v, d, l, mu⟩; simp [ValidSRGTuple] at hv; omega
  · have hNpos : 0 < N := by omega
    let enc : Nat × Nat × Nat × Nat → Fin N × Fin N × Fin N × Fin N := fun t =>
      match t with
      | (v, d, l, mu) =>
        @dite _ (ValidSRGTuple N (v, d, l, mu)) (Classical.propDecidable _)
          (fun h =>
            (⟨v - 1, by simp [ValidSRGTuple] at h; omega⟩,
             ⟨d, by simp [ValidSRGTuple] at h; omega⟩,
             ⟨l, by simp [ValidSRGTuple] at h; omega⟩,
             ⟨mu, by simp [ValidSRGTuple] at h; omega⟩))
          (fun _ => (⟨0, hNpos⟩, ⟨0, hNpos⟩, ⟨0, hNpos⟩, ⟨0, hNpos⟩))
    have hnd_enc : (T.map enc).Nodup := by
      have hgen : ∀ (ys : List (Nat × Nat × Nat × Nat)),
          ys.Nodup → (∀ t ∈ ys, ValidSRGTuple N t) → (ys.map enc).Nodup := by
        intro ys hnd' hv'
        induction ys with
        | nil => exact List.nodup_nil
        | cons a rest ih =>
          rw [List.nodup_cons] at hnd'
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd'.2 (fun t ht => hv' t (List.mem_cons_of_mem _ ht))⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨b, hbrest, hab⟩
          have hva := hv' a (List.mem_cons_self ..)
          have hvb := hv' b (List.mem_cons_of_mem _ hbrest)
          rcases a with ⟨av, ad, al, am⟩; rcases b with ⟨bv, bd, bl, bm⟩
          dsimp only [enc] at hab
          simp only [hvb, hva, ↓reduceDIte] at hab
          have h1 := congrArg (fun x => x.1.val) hab
          have h2 := congrArg (fun x => x.2.1.val) hab
          have h3 := congrArg (fun x => x.2.2.1.val) hab
          have h4 := congrArg (fun x => x.2.2.2.val) hab
          dsimp at h1 h2 h3 h4
          simp [ValidSRGTuple] at hva hvb
          have hv_eq : bv = av := by omega
          have hd_eq : bd = ad := by omega
          have hl_eq : bl = al := by omega
          have hm_eq : bm = am := by omega
          subst hv_eq; subst hd_eq; subst hl_eq; subst hm_eq
          exact hnd'.1 hbrest
      exact hgen T hnd hvalid
    have hsub : ∀ x ∈ T.map enc, x ∈ allParamTuples4 N := by
      intro x _
      rcases x with ⟨v, d, l, mu⟩
      unfold allParamTuples4
      rw [List.mem_flatMap]; refine ⟨v, List.mem_finRange _, ?_⟩
      rw [List.mem_flatMap]; refine ⟨d, List.mem_finRange _, ?_⟩
      rw [List.mem_flatMap]; refine ⟨l, List.mem_finRange _, ?_⟩
      rw [List.mem_map]; exact ⟨mu, List.mem_finRange _, rfl⟩
    have hle := length_le_of_nodup_subset_classical hnd_enc hsub
    rw [List.length_map, allParamTuples4_length] at hle
    exact hle

-- Helper: for any N >= 4 * k0^2, there exists k >= k0 with 4*k^2 <= N < 4*(k+1)^2!
theorem exists_quad_bracket (k0 N : Nat) (hN : 4 * k0 ^ 2 ≤ N) :
    ∃ k : Nat, k0 ≤ k ∧ 4 * k ^ 2 ≤ N ∧ N < 4 * (k + 1) ^ 2 := by
  -- Induction on N - 4 * k0^2
  suffices h : ∀ (d k : Nat), 4 * k ^ 2 ≤ N → N - 4 * k ^ 2 ≤ d →
      ∃ k' : Nat, k ≤ k' ∧ 4 * k' ^ 2 ≤ N ∧ N < 4 * (k' + 1) ^ 2 by
    exact h (N - 4 * k0 ^ 2) k0 hN (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro k hk hdiff
    have heq : N = 4 * k ^ 2 := by omega
    refine ⟨k, Nat.le_refl _, hk, ?_⟩
    rw [heq]
    have : k ^ 2 < (k + 1) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    omega
  | succ d ih =>
    intro k hk hdiff
    by_cases hlt : N < 4 * (k + 1) ^ 2
    · exact ⟨k, Nat.le_refl _, hk, hlt⟩
    · have hk1 : 4 * (k + 1) ^ 2 ≤ N := by omega
      have hinc : 4 * k ^ 2 < 4 * (k + 1) ^ 2 := by
        have : k ^ 2 < (k + 1) ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
        omega
      rcases ih (k + 1) hk1 (by omega) with ⟨k', hk'ge, hk'le, hk'lt⟩
      exact ⟨k', by omega, hk'le, hk'lt⟩

theorem two_pow_ge_self (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

-- ============================================================================
-- MASTER THEOREM FOR OPEN PROBLEM 3:
-- 1. Exponential Cospectral Fiber: For EVERY k >= 55, a SINGLE primitive SRG
--    parameter tuple (4*k^2, 6*k - 3, 2*k, 6) contains at least
--    2^k * (4*(k+1)^2)^4 pairwise non-isomorphic mutually cospectral SRGs!
-- 2. Asymptotic Graph-Level Cospectral Fraction -> 1:
--    For EVERY M : Nat, there exists N₀ such that for EVERY N >= N₀,
--    there exists a single-parameter fiber S of pairwise non-isomorphic
--    primitive SRGs on v <= N vertices (all mutually cospectral with
--    identical spectral moments of every order p in Nat!) such that
--    for EVERY list T of uniquely-determined primitive SRGs on <= N vertices
--    (bounded by |T| <= N^4 via srg_param_tuples_le_pow4):
--      M * T.length <= S.length   (and 2 <= S.length, so EVERY member of S has a mate!).
--    Equivalently: the fraction of primitive SRGs on <= N vertices with a
--    cospectral mate converges to 1 exponentially fast as N -> infinity!
-- ============================================================================

theorem open_problem_3_single_fiber_ge (k : Nat) (hk : 55 ≤ k) :
    let m := 2 * k
    ∃ S : List (LatinSquare m),
      S.Nodup ∧
      (∀ L ∈ S, IsPrimitiveSRG (m * m) (3 * (m - 1)) m 6 (lsGraph (by omega : 0 < m) L)) ∧
      (∀ L₁ ∈ S, ∀ L₂ ∈ S, ∀ p : Nat,
        matTrace (matPow (adjMat (lsGraph (by omega : 0 < m) L₁)) p) =
        matTrace (matPow (adjMat (lsGraph (by omega : 0 < m) L₂)) p)) ∧
      (∀ L₁ ∈ S, ∀ L₂ ∈ S, L₁ ≠ L₂ →
        ¬ Nonempty (GraphIso (lsGraph (by omega : 0 < m) L₁) (lsGraph (by omega : 0 < m) L₂))) ∧
      2 ^ k * (4 * (k + 1) ^ 2) ^ 4 ≤ S.length := by
  intro m
  rcases nonIso_srg_exponential_fiber k (by omega) with ⟨S, hnd, hprim, hmom, hnoniso, hlen⟩
  refine ⟨S, hnd, hprim, hmom, hnoniso, ?_⟩
  have hexp := exp_beats_paratopy_poly k hk
  have hDpos : 0 < 6 * ((m ^ m) ^ 3) := by
    have h1 : 1 ≤ m ^ m := Nat.one_le_pow m m (by omega)
    have h2 : 1 ≤ (m ^ m) ^ 3 := Nat.one_le_pow 3 (m ^ m) h1
    omega
  have hmul : (6 * ((m ^ m) ^ 3)) * (2 ^ k * (4 * (k + 1) ^ 2) ^ 4) ≤ (6 * ((m ^ m) ^ 3)) * S.length := by
    calc (6 * ((m ^ m) ^ 3)) * (2 ^ k * (4 * (k + 1) ^ 2) ^ 4)
        = 2 ^ k * (6 * ((2 * k) ^ (2 * k)) ^ 3) * (4 * (k + 1) ^ 2) ^ 4 := by
          dsimp only [m]
          rw [Nat.mul_left_comm (6 * ((2 * k) ^ (2 * k)) ^ 3) (2 ^ k), ← Nat.mul_assoc]
      _ ≤ 2 ^ (k * k) := hexp
      _ ≤ 6 * ((m ^ m) ^ 3) * S.length := hlen
  exact Nat.le_of_mul_le_mul_left hmul hDpos

theorem open_problem_3_complete (M : Nat) :
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
      ∃ (k : Nat) (hk : 55 ≤ k) (S : List (LatinSquare (2 * k))),
        (2 * k) * (2 * k) ≤ N ∧ S.Nodup ∧ 2 ≤ S.length ∧
        (∀ L ∈ S, IsPrimitiveSRG ((2 * k) * (2 * k)) (3 * (2 * k - 1)) (2 * k) 6 (lsGraph (by omega : 0 < 2 * k) L)) ∧
        (∀ L₁ ∈ S, ∀ L₂ ∈ S, ∀ p : Nat,
          matTrace (matPow (adjMat (lsGraph (by omega : 0 < 2 * k) L₁)) p) =
          matTrace (matPow (adjMat (lsGraph (by omega : 0 < 2 * k) L₂)) p)) ∧
        (∀ L₁ ∈ S, ∀ L₂ ∈ S, L₁ ≠ L₂ →
          ¬ Nonempty (GraphIso (lsGraph (by omega : 0 < 2 * k) L₁) (lsGraph (by omega : 0 < 2 * k) L₂))) ∧
        (∀ T : List (Nat × Nat × Nat × Nat), T.Nodup → (∀ t ∈ T, ValidSRGTuple N t) →
          M * T.length ≤ S.length) := by
  let k0 := max 55 M
  refine ⟨4 * k0 ^ 2, ?_⟩
  intro N hN
  rcases exists_quad_bracket k0 N hN with ⟨k, hk_ge, h4k_le, hN_lt⟩
  have hk55 : 55 ≤ k := Nat.le_trans (Nat.le_max_left 55 M) hk_ge
  have hkM : M ≤ k := Nat.le_trans (Nat.le_max_right 55 M) hk_ge
  rcases open_problem_3_single_fiber_ge k hk55 with ⟨S, hnd, hprim, hmom, hnoniso, hSlen⟩
  refine ⟨k, hk55, S, ?_, hnd, ?_, hprim, hmom, hnoniso, ?_⟩
  · have hsq : (2 * k) * (2 * k) = 4 * k ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      calc (2 * k) * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k (2 * k)
        _ = 2 * (2 * (k * k)) := by rw [Nat.mul_left_comm k 2 k]
        _ = 4 * (k * k) := (Nat.mul_assoc 2 2 (k * k)).symm
    omega
  · have h2k : 2 ≤ 2 ^ k := by
      have := two_pow_ge_self k; omega
    have hpoly : 1 ≤ (4 * (k + 1) ^ 2) ^ 4 := by
      have hsq : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
      exact Nat.one_le_pow 4 (4 * (k + 1) ^ 2) (by omega)
    have hge2 : 2 ≤ 2 ^ k * (4 * (k + 1) ^ 2) ^ 4 := by
      calc 2 = 2 * 1 := by omega
        _ ≤ 2 ^ k * (4 * (k + 1) ^ 2) ^ 4 := Nat.mul_le_mul h2k hpoly
    exact Nat.le_trans hge2 hSlen
  · intro T hTnd hTval
    have hTle : T.length ≤ N ^ 4 := srg_param_tuples_le_pow4 N T hTnd hTval
    have hN4 : N ^ 4 ≤ (4 * (k + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left (Nat.le_of_lt hN_lt) 4
    have hM2k : M ≤ 2 ^ k := Nat.le_trans hkM (two_pow_ge_self k)
    calc M * T.length
        ≤ 2 ^ k * (4 * (k + 1) ^ 2) ^ 4 := Nat.mul_le_mul hM2k (Nat.le_trans hTle hN4)
      _ ≤ S.length := hSlen

end SpectralWL






