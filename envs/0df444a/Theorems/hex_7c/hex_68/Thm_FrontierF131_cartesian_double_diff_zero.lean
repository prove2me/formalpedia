-- Prove2me | Theorems.hex_7c.hex_68.Thm_FrontierF131_cartesian_double_diff_zero
-- name    : FrontierF131.cartesian_double_diff_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:44:02.266711+00:00
-- url     : https://prove2.me/theorems/7c680d9e-7cd2-5126-9b1e-3a0f7a60d85f
-- title:
--   Cartesian double diff zero: 1. Universal additive double-difference annihilation for arbitrary integer factor entries:
-- statement:
--   1. Universal additive double-difference annihilation for arbitrary integer factor entries:
--       (a_i + b_j) - (a_i + b_0) - (a_0 + b_j) + (a_0 + b_0) = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF131.cartesian_double_diff_zero` from `src/lean/CartesianDistanceHammingSNFCore.lean` (`ARR-2026-6DW6TP5GA69CWAZZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Distance Matrices on Cartesian Products, Mixed Hamming Graphs, and Arbitrary Tree-Hamming Hybrids", AIRR.SCIENCE record ARR-2026-6DW6TP5GA69CWAZZ, https://airr.science/papers/ARR-2026-6DW6TP5GA69CWAZZ/ â€” src/lean/CartesianDistanceHammingSNFCore.lean#L12-L16

theorem FrontierF131.cartesian_double_diff_zero (a0 ai b0 bj : Int) :
    (ai + bj) - (ai + b0) - (a0 + bj) + (a0 + b0) = 0 := by sorry
