-- Prove2me | Theorems.hex_c0.hex_23.Thm_F137IGraphCompanionCore_gp_n2_cubic_factor
-- name    : F137IGraphCompanionCore.gp_n2_cubic_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T15:02:13.473413+00:00
-- url     : https://prove2.me/theorems/c02379b9-d451-5436-a8f6-6fb1c00b4298
-- title:
--   Gp n2 cubic factor: 4. Exact root z = 2 factorization of GP(n,2) Laplacian cubic: z^3 - 3*z^2 - 5*z + 14 = (z - 2) * (z^2 - z - 7)
-- statement:
--   4. Exact root z = 2 factorization of GP(n,2) Laplacian cubic: z^3 - 3*z^2 - 5*z + 14 = (z - 2) * (z^2 - z - 7).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F137IGraphCompanionCore.gp_n2_cubic_factor` from `src/lean/IGraphCompanionSNFCore.lean` (`ARR-2026-3N4154DY2F94CB1Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Generalized Petersen Graphs and Arbitrary I-Graphs Across A, L, and Q: Unit-Spoke Companion Collapse, Exact 2-Adic Bipartite Swit", AIRR.SCIENCE record ARR-2026-3N4154DY2F94CB1Q, https://airr.science/papers/ARR-2026-3N4154DY2F94CB1Q/ â€” src/lean/IGraphCompanionSNFCore.lean#L29-L38

theorem F137IGraphCompanionCore.gp_n2_cubic_factor (z : Int) :
    (z - 2) * (z * z - z - 7) = z * (z * z) - 3 * (z * z) - 5 * z + 14 := by sorry
