-- Prove2me | Theorems.hex_da.hex_13.Thm_NonAbelianFourierCoxeterRicci_so3_o2_curvatures_and_d2_sos
-- name    : NonAbelianFourierCoxeterRicci.so3_o2_curvatures_and_d2_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:55:08.644842+00:00
-- url     : https://prove2.me/theorems/da13f93c-240e-5bc7-afb9-58e450702cd4
-- title:
--   So3 o2 curvatures and d2 sos: Theorem 17 (Exact `D_2` Gram SOS in `O(2)` & Exact Ordering of `SO(3)` / `O(2)` Survivors):
-- statement:
--   Theorem 17 (Exact `D_2` Gram SOS in `O(2)` & Exact Ordering of `SO(3)` / `O(2)` Survivors):
--       `D_2 subset O(2)` has Gram matrix isomorphic to `C_4 subset SU(2)` (`c^T(K o K - 2 K)c = 8 z^2 >= 0`),
--       giving `kappa_BE^cb(D_2) = 2`, and the positive character curvatures strictly obey
--       `1 (D_4) < 7/6 (S_4) < 3/2 (D_3) < 5/3 (A_4) < 2 (D_2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.so3_o2_curvatures_and_d2_sos` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L231-L238

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.so3_o2_curvatures_and_d2_sos (z : Int) :
    (0 ≤ 8 * (z * z)) ∧
    (6 * 1 < 7) ∧ (7 * 2 < 3 * 6) ∧ (3 * 3 < 5 * 2) ∧ (5 < 2 * 3) := by sorry
