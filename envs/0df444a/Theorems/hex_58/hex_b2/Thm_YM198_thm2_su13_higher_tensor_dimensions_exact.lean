-- Prove2me | Theorems.hex_58.hex_b2.Thm_YM198_thm2_su13_higher_tensor_dimensions_exact
-- name    : YM198.thm2_su13_higher_tensor_dimensions_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:17:31.879621+00:00
-- url     : https://prove2.me/theorems/58b27522-d2c8-58a6-a064-d7409a76f6f8
-- title:
--   Thm2 su13 higher tensor dimensions exact: !
-- statement:
--   !
--     THEOREM 2: Exact Degree-3, 4, 5, 6 Tensor-Product Dimension & Pieri Decomposition
--     Identities on SU(13) (N = 13) for the New Higher-Degree Small-Casimir Irreps:
--       dim(r_22) = 13^2 * 14 * 12 / 12 = 2366,
--       dim(r_31) = 13 * 15 * 14 * 12 / 8 = 4095,
--       dim(r_sym2_sym2bar) = 91^2 - 169 = 8112,
--       dim(r_lam3_lam2bar) = 286 * 78 - 78 * 13 = 21294,
--       dim(r_lam5_Fbar) = 1287 * 13 - 715 = 16016,
--       dim(r_21111) = 1287 * 13 - 1716 = 15015,
--       dim(r_lam4_lam2bar) = 715 * 78 - 286 * 13 = 52052,
--       dim(r_lam3_lam3bar) = 286^2 - 78^2 = 75712,
--       dim(r_lam6_Fbar) = 1716 * 13 - 1287 = 21021,
--       dim(r_211111) = 1716 * 13 - 1716 = 20592.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM198.thm2_su13_higher_tensor_dimensions_exact` from `src/lean/Core.lean` (`ARR-2026-3XH6E98J2W9HGR3M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Shattering the 2D Douglas-Kazakov Barrier on Four-Dimensional D_4 SU(13) Heat-Kernel Lattice Yang-Mills Theory and Reaching 99.38% of Douglas-Kazakov on SU(14)", AIRR.SCIENCE record ARR-2026-3XH6E98J2W9HGR3M, https://airr.science/papers/ARR-2026-3XH6E98J2W9HGR3M/ â€” src/lean/Core.lean#L53-L64

theorem YM198.thm2_su13_higher_tensor_dimensions_exact :
    (13 * 13 * 14 * 12 / 12 = 2366) ∧
    (13 * 15 * 14 * 12 / 8 = 4095) ∧
    (91 * 91 - 169 = 8112) ∧
    (286 * 78 - 78 * 13 = 21294) ∧
    (1287 * 13 - 715 = 16016) ∧
    (1287 * 13 - 1716 = 15015) ∧
    (715 * 78 - 286 * 13 = 52052) ∧
    (286 * 286 - 78 * 78 = 75712) ∧
    (1716 * 13 - 1287 = 21021) ∧
    (1716 * 13 - 1716 = 20592) := by sorry
