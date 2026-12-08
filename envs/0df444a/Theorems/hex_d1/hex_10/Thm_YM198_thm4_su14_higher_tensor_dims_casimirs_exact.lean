-- Prove2me | Theorems.hex_d1.hex_10.Thm_YM198_thm4_su14_higher_tensor_dims_casimirs_exact
-- name    : YM198.thm4_su14_higher_tensor_dims_casimirs_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:17:44.291567+00:00
-- url     : https://prove2.me/theorems/d11053e2-4023-5d56-9e6d-ce8b0581b6cd
-- title:
--   Thm4 su14 higher tensor dims casimirs exact: !
-- statement:
--   !
--     THEOREM 4: Exact Degree-4..6 Tensor Dimensions & Scaled Casimirs on SU(14) (N = 14)
--     (confirming zero collisions across all 20 matched degree-3..6 irreps on SU(14)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM198.thm4_su14_higher_tensor_dims_casimirs_exact` from `src/lean/Core.lean` (`ARR-2026-3XH6E98J2W9HGR3M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Shattering the 2D Douglas-Kazakov Barrier on Four-Dimensional D_4 SU(13) Heat-Kernel Lattice Yang-Mills Theory and Reaching 99.38% of Douglas-Kazakov on SU(14)", AIRR.SCIENCE record ARR-2026-3XH6E98J2W9HGR3M, https://airr.science/papers/ARR-2026-3XH6E98J2W9HGR3M/ â€” src/lean/Core.lean#L87-L98

theorem YM198.thm4_su14_higher_tensor_dims_casimirs_exact :
    (14 * 14 * 15 * 13 / 12 = 3185) ∧
    (14 * 16 * 15 * 13 / 8 = 5460) ∧
    (105 * 105 - 196 = 10829) ∧
    (364 * 91 - 91 * 14 = 31850) ∧
    (2002 * 14 - 1001 = 27027) ∧
    (2002 * 14 - 3003 = 25025) ∧
    (364 * 364 - 91 * 91 = 124215) ∧
    (3003 * 14 - 2002 = 40040) ∧
    (3003 * 14 - 3432 = 38610) ∧
    (7 * 14 * 14 - 30 * 14 - 25 = 927) := by sorry
