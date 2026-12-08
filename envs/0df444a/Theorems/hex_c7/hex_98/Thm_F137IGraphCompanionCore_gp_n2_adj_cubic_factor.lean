-- Prove2me | Theorems.hex_c7.hex_98.Thm_F137IGraphCompanionCore_gp_n2_adj_cubic_factor
-- name    : F137IGraphCompanionCore.gp_n2_adj_cubic_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T15:08:08.328411+00:00
-- url     : https://prove2.me/theorems/c798605c-92d7-5f3b-95e8-2ab7f209fc11
-- title:
--   Gp n2 adj cubic factor: 10. Normalized GP(n,2) Adjacency Chebyshev cubic: z*(z^2 - 2) - 1 = z^3 - 2*z - 1 = (z + 1)*(z^2 - z - 1)
-- statement:
--   10. Normalized GP(n,2) Adjacency Chebyshev cubic: z*(z^2 - 2) - 1 = z^3 - 2*z - 1 = (z + 1)*(z^2 - z - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F137IGraphCompanionCore.gp_n2_adj_cubic_factor` from `src/lean/IGraphCompanionSNFCore.lean` (`ARR-2026-3N4154DY2F94CB1Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Generalized Petersen Graphs and Arbitrary I-Graphs Across A, L, and Q: Unit-Spoke Companion Collapse, Exact 2-Adic Bipartite Swit", AIRR.SCIENCE record ARR-2026-3N4154DY2F94CB1Q, https://airr.science/papers/ARR-2026-3N4154DY2F94CB1Q/ â€” src/lean/IGraphCompanionSNFCore.lean#L57-L66

theorem F137IGraphCompanionCore.gp_n2_adj_cubic_factor (z : Int) :
    (z + 1) * (z * z - z - 1) = z * (z * z - 2) - 1 := by sorry
