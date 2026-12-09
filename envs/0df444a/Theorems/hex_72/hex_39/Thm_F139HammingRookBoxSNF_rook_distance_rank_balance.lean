-- Prove2me | Theorems.hex_72.hex_39.Thm_F139HammingRookBoxSNF_rook_distance_rank_balance
-- name    : F139HammingRookBoxSNF.rook_distance_rank_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:33:16.178002+00:00
-- url     : https://prove2.me/theorems/7239d384-debb-57c3-ac98-b4403b30d382
-- title:
--   Rook distance rank balance: 3. Rook's graph distance matrix rank + nullity balance: (m+n-1) + (m-1)*(n-1) = m*n
-- statement:
--   3. Rook's graph distance matrix rank + nullity balance: (m+n-1) + (m-1)*(n-1) = m*n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F139HammingRookBoxSNF.rook_distance_rank_balance` from `src/lean/HammingRookBoxSNFCore.lean` (`ARR-2026-31AW0JXA6X97CV7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Rook's Graphs, Arbitrary-Dimensional Box Distance Tensors, and Hamming Graphs", AIRR.SCIENCE record ARR-2026-31AW0JXA6X97CV7E, https://airr.science/papers/ARR-2026-31AW0JXA6X97CV7E/ — src/lean/HammingRookBoxSNFCore.lean#L20-L26

theorem F139HammingRookBoxSNF.rook_distance_rank_balance (m n : Int) :
    (m + n - 1) + (m - 1) * (n - 1) = m * n := by sorry
