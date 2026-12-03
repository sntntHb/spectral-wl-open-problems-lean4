# Complete Resolution of All Three Open Problems on Spectral Moment Invariants, Laplacian Positional Encodings, and SRG Cospectral Fibers (`FORM-20993`)

[![Verify Lean 4](https://github.com/sntntHb/spectral-wl-open-problems-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/spectral-wl-open-problems-lean4/actions/workflows/verify.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24710539.svg)](https://doi.org/10.5281/zenodo.24710539)
[![Unsolved Science PR #3358](https://img.shields.io/badge/unsolved--science-PR%20%233358-blue)](https://github.com/Okidoki9903/unsolved-science/pull/3358)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24710539](https://doi.org/10.5281/zenodo.24710539) ([Record 24710539](https://zenodo.org/records/24710539))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24710538](https://doi.org/10.5281/zenodo.24710538)

A **self-contained pure Lean 4 (`v4.36.0`) core formalization** and standalone mathematical paper resolving all three Open Problems posed in Section 8 (p. 26) of Murat Ozcek (2026), *"Spectral Moment Invariants and the Weisfeiler–Leman Hierarchy: Separating Power, a Fundamental Limitation, and Three Open Problems"* (*PMTCS*, Vol. 6, No. 1, pp. 22–26, DOI [`10.54216/PMTCS.060103`](https://doi.org/10.54216/PMTCS.060103); **`FORM-20993`**).

---

## Main Theorems Verified in Lean 4

In [`SpectralWL.lean`](SpectralWL.lean) (4,945 lines, **766 audited declarations**, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Open Problem | Resolution & Key Lean 4 Theorems |
|---|---|
| **Open Problem 1** (`open_problem_1_complete`) | Both $`G_S`$ (Shrikhande) and $`G_R = L(K_{4,4})`$ are $`\mathrm{srg}(16,6,2,2)`$ with identical spectral moments $`\mathrm{tr}(A^p) = 6^p + 6 \cdot 2^p + 9 \cdot (-2)^p`$ for all $`p \in \mathbb{N}`$ (`srg_all_spectral_moments_eq`, `srg16_trace_exact`), exact 2-WL / Bose–Mesner indistinguishability (`srg16_pairColor_counts`), identical homomorphism counts for all 531 arbitrary binary relations on $`k \le 3`$ vertices (`srg16_hom_le3_eq`), and identical counts for all 63 non-$`K_4`$ labeled 4-vertex simple graphs (`srg16_hom4_nonK4_eq`). Minimum separating pattern size is **$`k^* = 4`$**, uniquely achieved by $`K_4`$: $`\mathrm{hom}(K_4, G_S) = 0 \ne 192 = \mathrm{hom}(K_4, G_R)`$. |
| **Open Problem 2** (`open_problem_2_complete`, `laplacian_projectors_exact`, `orth_basis_gram_complete`) | Exact $`\mathbb{Q}`$-projectors $`P_0 = \frac{1}{16}J`$ ($`\dim 1`$), $`P_4 = \frac{1}{8}(4I+2A-J)`$ ($`\dim 6`$), $`P_8 = \frac{1}{16}(8I-4A+J)`$ ($`\dim 9`$) and the $`O(d)`$-Gram completeness theorem rule out all canonical basis-/sign-invariant encodings of eigenspace dimension $`< 6`$ and **all** 1-, 2-, 3-tuple and 2-WL spectral readouts (`open_problem_2_triple_Q4_blind`, `open_problem_2_triple_Q8_blind`). Separation holds at **minimum eigenspace dimension $`d = 6`$** ($`E_4`$; or $`7`$ including $`E_0`$) and **order $`r = 4`$** (3-WL): the $`S_{16} \times O(6)`$-invariant Gram polynomial $`\Phi_4(8P_4(G)) = 64 \cdot \mathrm{hom}(K_4, G)`$ (`phi4_Q4_eq_64_homK4`) gives $`0`$ on $`G_S`$ vs. $`12288`$ on $`G_R`$ ($`\Phi_4(P_4) = 0`$ vs. $`3/64`$). |
| **Open Problem 3** (`open_problem_3_complete`, `nonIso_srg_exponential_fiber`, `lsGraph_clique_is_line`) | Elementary block-flip Latin square primitive SRGs $`L_3(2k)`$ ($`v = 4k^2`$, parameters $`(4k^2, 6k-3, 2k, 6)`$) satisfy 5-clique rigidity for $`m \ge 5`$ and paratopy orbit bounds $`\le 6(m^m)^3`$, yielding a single-parameter cospectral fiber $`S`$ of size $`\ge 2^k N^4`$ for all $`k \ge 55`$ against $`\le N^4`$ feasible parameter tuples (`srg_param_tuples_le_pow4`). Hence the **graph-level cospectral-mate fraction** on primitive SRGs converges to $`1`$ exponentially fast, contrasting Haemers' conjecture and explaining why $`O(pn^3)`$ spectral moments require Babai's $`\exp(\tilde{O}(n^{1/5}))`$ isomorphism resolution inside massive cospectral fibers. *(Explicitly distinguished from parameter-tuple limiting density.)* |

---

## Repository Contents

- [`SpectralWL.lean`](SpectralWL.lean) — Self-contained pure Lean 4 (`v4.36.0`) formalization.
- [`verify_all.py`](verify_all.py) — Independent pure-stdlib Python verifier (4/4 suites passed, exit code 0).
- [`paper/spectral_wl_open_problems.tex`](paper/spectral_wl_open_problems.tex) — Standalone LaTeX manuscript.
- [`lean-toolchain`](lean-toolchain), [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`LICENSE`](LICENSE).

## Verification

```bash
lean SpectralWL.lean
python verify_all.py
```

## License

MIT License. See [`LICENSE`](LICENSE).
