-- Prove2me | Theorems.hex_d5.hex_37.Thm_F137IGraphCompanionCore_gp_n2_signless_cubic
-- name    : F137IGraphCompanionCore.gp_n2_signless_cubic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T15:08:13.883326+00:00
-- url     : https://prove2.me/theorems/d5375076-f8e1-5903-a9ce-37ad0650a859
-- title:
--   Gp n2 signless cubic
-- statement:
--   11. Normalized GP(n,2) Signless Laplacian Chebyshev cubic: (3 + z)*(3 + (z^2 - 2)) - 1 = z^3 + 3*z^2 + z + 2 (evaluates to 4 at z = -2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F137IGraphCompanionCore.gp_n2_signless_cubic` from `src/lean/IGraphCompanionSNFCore.lean` (`ARR-2026-3N4154DY2F94CB1Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Generalized Petersen Graphs and Arbitrary I-Graphs Across A, L, and Q: Unit-Spoke Companion Collapse, Exact 2-Adic Bipartite Swit", AIRR.SCIENCE record ARR-2026-3N4154DY2F94CB1Q, https://airr.science/papers/ARR-2026-3N4154DY2F94CB1Q/ â€” src/lean/IGraphCompanionSNFCore.lean#L70-L77

theorem F137IGraphCompanionCore.gp_n2_signless_cubic (z : Int) :
    (3 + z) * (3 + (z * z - 2)) - 1 = z * (z * z) + 3 * (z * z) + z + 2 := by sorry
