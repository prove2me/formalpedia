-- Prove2me | Theorems.hex_6f.hex_e4.Thm_F137IGraphCompanionCore_companion_reduction_dim
-- name    : F137IGraphCompanionCore.companion_reduction_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:59:14.033201+00:00
-- url     : https://prove2.me/theorems/6fe416ea-ea73-5357-b695-110220d6a7b6
-- title:
--   Companion reduction dim: 2. Companion matrix reduction rank balance for n >= j + k: (2n - 2*(j+k)) + 2*(j+k) = 2*n
-- statement:
--   2. Companion matrix reduction rank balance for n >= j + k: (2n - 2*(j+k)) + 2*(j+k) = 2*n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F137IGraphCompanionCore.companion_reduction_dim` from `src/lean/IGraphCompanionSNFCore.lean` (`ARR-2026-3N4154DY2F94CB1Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Generalized Petersen Graphs and Arbitrary I-Graphs Across A, L, and Q: Unit-Spoke Companion Collapse, Exact 2-Adic Bipartite Swit", AIRR.SCIENCE record ARR-2026-3N4154DY2F94CB1Q, https://airr.science/papers/ARR-2026-3N4154DY2F94CB1Q/ â€” src/lean/IGraphCompanionSNFCore.lean#L15-L16

theorem F137IGraphCompanionCore.companion_reduction_dim (n j k : Nat) (h : j + k <= n) :
    (2 * n - 2 * (j + k)) + 2 * (j + k) = 2 * n := by sorry
