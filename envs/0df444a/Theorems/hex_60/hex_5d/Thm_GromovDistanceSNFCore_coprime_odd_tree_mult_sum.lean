-- Prove2me | Theorems.hex_60.hex_5d.Thm_GromovDistanceSNFCore_coprime_odd_tree_mult_sum
-- name    : GromovDistanceSNFCore.coprime_odd_tree_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:03:54.327974+00:00
-- url     : https://prove2.me/theorems/605d5d60-0e87-545e-bb05-5cdb3c26ce2b
-- title:
--   Coprime odd tree mult sum: 9. Pairwise-coprime odd weighted tree multiplicity sum (m >= 3 edges, n = m + 1):
-- statement:
--   9. Pairwise-coprime odd weighted tree multiplicity sum (m >= 3 edges, n = m + 1):
--       2 + (m - 3) + 1 + 1 = m + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.coprime_odd_tree_mult_sum` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L65-L69

theorem GromovDistanceSNFCore.coprime_odd_tree_mult_sum (m : Nat) (hm : 3 <= m) :
    2 + (m - 3) + 1 + 1 = m + 1 := by sorry
