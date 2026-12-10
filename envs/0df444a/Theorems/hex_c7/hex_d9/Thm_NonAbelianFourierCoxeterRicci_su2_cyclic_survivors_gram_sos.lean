-- Prove2me | Theorems.hex_c7.hex_d9.Thm_NonAbelianFourierCoxeterRicci_su2_cyclic_survivors_gram_sos
-- name    : NonAbelianFourierCoxeterRicci.su2_cyclic_survivors_gram_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:54:56.03468+00:00
-- url     : https://prove2.me/theorems/c7d9340e-218c-523c-bda4-c981347eabea
-- title:
--   Su2 cyclic survivors gram sos: Theorem 15 (Exact Hadamard-Square Gram SOS Proofs for `C_2`, `C_3`, and `C_4` in `SU(2)`):
-- statement:
--   Theorem 15 (Exact Hadamard-Square Gram SOS Proofs for `C_2`, `C_3`, and `C_4` in `SU(2)`):
--       Proves directly over `Z` that `K o K - kappa * K >= 0` with exact saturating nullvectors:
--       - `C_2`: `K = [4]`, `kappa = 4`, `(4^2 - 4*4) x^2 = 0`.
--       - `C_3`: `K = [[3, 3/2], [3/2, 3]]`, `kappa = 5/2`, cleared form `4 * c^T (K o K - (5/2) K) c = 6 (x - y)^2 >= 0`,
--         vanishing at `(1, 1)` where `c^T K c = 9 > 0`.
--       - `C_4`: `K = [[2, 0, 2], [0, 2, 2], [2, 2, 4]]`, `kappa = 2`, exact form `c^T (K o K - 2 K) c = 8 z^2 >= 0`,
--         vanishing at `(1, 0, 0)` where `c^T K c = 2 > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.su2_cyclic_survivors_gram_sos` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L193-L206

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.su2_cyclic_survivors_gram_sos (x y z : Int) :
    ((16 - 4 * 4) * x * x = 0) ∧
    (6 * x * x - 12 * x * y + 6 * y * y = 6 * ((x - y) * (x - y)) ∧ 0 ≤ 6 * ((x - y) * (x - y))) ∧
    ((4 - 4) * x * x + (4 - 4) * y * y + (16 - 8) * z * z + 2 * (4 - 4) * x * z + 2 * (4 - 4) * y * z = 8 * (z * z) ∧
      0 ≤ 8 * (z * z)) := by sorry
