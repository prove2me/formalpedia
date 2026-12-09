-- Prove2me | Theorems.hex_99.hex_f6.Thm_FrontierF131_tree_k2_equivalence_rank_preservation
-- name    : FrontierF131.tree_k2_equivalence_rank_preservation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:45:19.639929+00:00
-- url     : https://prove2.me/theorems/99f65f52-62c5-5709-a0e3-a24984361cf2
-- title:
--   Tree k2 equivalence rank preservation: 14. Exact 2-edge tree vs K_2 x K_2 equivalence:
-- statement:
--   14. Exact 2-edge tree vs K_2 x K_2 equivalence:
--       every tree T with m edges contributes m unit-border -2 diagonal blocks identical to Q_m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF131.tree_k2_equivalence_rank_preservation` from `src/lean/CartesianDistanceHammingSNFCore.lean` (`ARR-2026-6DW6TP5GA69CWAZZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Distance Matrices on Cartesian Products, Mixed Hamming Graphs, and Arbitrary Tree-Hamming Hybrids", AIRR.SCIENCE record ARR-2026-6DW6TP5GA69CWAZZ, https://airr.science/papers/ARR-2026-6DW6TP5GA69CWAZZ/ â€” src/lean/CartesianDistanceHammingSNFCore.lean#L109-L113

theorem FrontierF131.tree_k2_equivalence_rank_preservation (n_t q : Nat) :
    (n_t - 1) + (q - 1) = (n_t - 1) * (2 - 1) + (q - 1) := by sorry
