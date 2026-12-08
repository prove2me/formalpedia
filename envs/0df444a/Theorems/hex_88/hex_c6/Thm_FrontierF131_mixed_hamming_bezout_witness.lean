-- Prove2me | Theorems.hex_88.hex_c6.Thm_FrontierF131_mixed_hamming_bezout_witness
-- name    : FrontierF131.mixed_hamming_bezout_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:44:20.092508+00:00
-- url     : https://prove2.me/theorems/88c63eb3-80de-5f3b-ae01-6335699affa9
-- title:
--   Mixed hamming bezout witness: 4. Bezout unit-step witness for Theorem 2 minor-GCD upper bound:
-- statement:
--   4. Bezout unit-step witness for Theorem 2 minor-GCD upper bound:
--       q * P - (q - 1) * P = P holds for ALL integers q and P.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF131.mixed_hamming_bezout_witness` from `src/lean/CartesianDistanceHammingSNFCore.lean` (`ARR-2026-6DW6TP5GA69CWAZZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Distance Matrices on Cartesian Products, Mixed Hamming Graphs, and Arbitrary Tree-Hamming Hybrids", AIRR.SCIENCE record ARR-2026-6DW6TP5GA69CWAZZ, https://airr.science/papers/ARR-2026-6DW6TP5GA69CWAZZ/ â€” src/lean/CartesianDistanceHammingSNFCore.lean#L29-L35

theorem FrontierF131.mixed_hamming_bezout_witness (q P : Int) :
    q * P - (q - 1) * P = P := by sorry
