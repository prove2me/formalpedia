-- Prove2me | Theorems.hex_a7.hex_c9.Thm_F137IGraphCompanionCore_phi5_norm_five
-- name    : F137IGraphCompanionCore.phi5_norm_five
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T15:08:39.299938+00:00
-- url     : https://prove2.me/theorems/a7c9bf85-d85e-5ac3-88df-98b92dc0beea
-- title:
--   Phi5 norm five
-- statement:
--   14. Universal algebraic identity for Phi_5 norm 5 (implies (z+3)*(2-z) = 5 whenever z^2 + z - 1 = 0 in any ring).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F137IGraphCompanionCore.phi5_norm_five` from `src/lean/IGraphCompanionSNFCore.lean` (`ARR-2026-3N4154DY2F94CB1Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Generalized Petersen Graphs and Arbitrary I-Graphs Across A, L, and Q: Unit-Spoke Companion Collapse, Exact 2-Adic Bipartite Swit", AIRR.SCIENCE record ARR-2026-3N4154DY2F94CB1Q, https://airr.science/papers/ARR-2026-3N4154DY2F94CB1Q/ â€” src/lean/IGraphCompanionSNFCore.lean#L86-L92

theorem F137IGraphCompanionCore.phi5_norm_five (z : Int) :
    (z + 3) * (2 - z) + (z * z + z - 1) = 5 := by sorry
