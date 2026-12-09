-- Prove2me | Theorems.hex_6c.hex_84.Thm_F139HammingRookBoxSNF_cartesian_2d_nullity_sum
-- name    : F139HammingRookBoxSNF.cartesian_2d_nullity_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:34:35.565954+00:00
-- url     : https://prove2.me/theorems/6c84f673-01a1-58cc-84f9-a8caf98b064e
-- title:
--   Cartesian 2d nullity sum: 16. 2-fold Cartesian distance nullity bound exact sum: (1 + (n1-1) + (n2-1)) + (n1-1)*(n2-1) = n1*n2
-- statement:
--   16. 2-fold Cartesian distance nullity bound exact sum: (1 + (n1-1) + (n2-1)) + (n1-1)*(n2-1) = n1*n2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F139HammingRookBoxSNF.cartesian_2d_nullity_sum` from `src/lean/HammingRookBoxSNFCore.lean` (`ARR-2026-31AW0JXA6X97CV7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Rook's Graphs, Arbitrary-Dimensional Box Distance Tensors, and Hamming Graphs", AIRR.SCIENCE record ARR-2026-31AW0JXA6X97CV7E, https://airr.science/papers/ARR-2026-31AW0JXA6X97CV7E/ — src/lean/HammingRookBoxSNFCore.lean#L94-L100

theorem F139HammingRookBoxSNF.cartesian_2d_nullity_sum (n1 n2 : Int) :
    (1 + (n1 - 1) + (n2 - 1)) + (n1 - 1) * (n2 - 1) = n1 * n2 := by sorry
