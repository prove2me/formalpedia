-- Prove2me | Theorems.hex_61.hex_bf.Thm_FrontierF131_mixed_hamming_6_6_10_15_det
-- name    : FrontierF131.mixed_hamming_6_6_10_15_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:44:49.948515+00:00
-- url     : https://prove2.me/theorems/61bfc6b4-0283-5d60-b000-7c2bde6f1d8b
-- title:
--   Mixed hamming 6 6 10 15 det: 9. Exact mixed H(6, 6, 10, 15) determinant identity matching SNF [1, 1, 1, 6, 3150]
-- statement:
--   9. Exact mixed H(6, 6, 10, 15) determinant identity matching SNF [1, 1, 1, 6, 3150].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF131.mixed_hamming_6_6_10_15_det` from `src/lean/CartesianDistanceHammingSNFCore.lean` (`ARR-2026-6DW6TP5GA69CWAZZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Distance Matrices on Cartesian Products, Mixed Hamming Graphs, and Arbitrary Tree-Hamming Hybrids", AIRR.SCIENCE record ARR-2026-6DW6TP5GA69CWAZZ, https://airr.science/papers/ARR-2026-6DW6TP5GA69CWAZZ/ â€” src/lean/CartesianDistanceHammingSNFCore.lean#L75-L80

theorem FrontierF131.mixed_hamming_6_6_10_15_det :
    let delta :=
      5 * 6 * 10 * 15 + 6 * 5 * 10 * 15 + 6 * 6 * 9 * 15 + 6 * 6 * 10 * 14
    delta = 18900 ∧ 1 * 1 * 1 * 6 * 3150 = 18900 := by sorry
