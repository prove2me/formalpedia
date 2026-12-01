-- Prove2me | Theorems.hex_d4.hex_33.Thm_FixedWeightPrefixBoundary_fixed_weight_prefix_boundary_extrema
-- name    : FixedWeightPrefixBoundary.fixed_weight_prefix_boundary_extrema
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:08:06.697916+00:00
-- url     : https://prove2.me/theorems/d4339e28-2da1-5fd6-b8d5-2573dd87a3fe
-- title:
--   Exact prefix-trie boundary extrema at fixed cardinality
-- statement:
--   For integers n ≥ 1 and 1 ≤ k ≤ 2^n, consider every k-element subset S of the set of all n-bit Boolean words. At depth i, take the set of distinct length-i prefixes represented in S. Define E(S) as the sum of these prefix counts for i=0,…,n−1, plus 1 minus k (the number of missing child edges of the member trie). Every such S satisfies n−popcount(k−1) ≤ E(S) ≤ Σ_{i=0}^{n−1} min(2^i,k) + 1 − k, and each endpoint is attained by some legal S. Thus these are the exact minimum and maximum, not merely bounds.
-- source:
--   P04:092, P04:093, P04:094; source records event IDs P04:slack:1795740539.381789:01, P04:slack:1795741124.296489:01, P04:slack:1795741701.498629:01

import Definitions.hex_c8.hex_4e.Def_T69P04PrefixExtrema

theorem FixedWeightPrefixBoundary.fixed_weight_prefix_boundary_extrema (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ 2 ^ n) : let family := FixedWeightPrefixBoundary.legalSets n k; let lower := n - FixedWeightPrefixBoundary.binaryPopcount (k - 1); let upper := (∑ i : Fin n, min (2 ^ i.val) k) + 1 - k; (∀ S ∈ family, lower ≤ FixedWeightPrefixBoundary.boundaryCount S ∧ FixedWeightPrefixBoundary.boundaryCount S ≤ upper) ∧ (∃ S ∈ family, FixedWeightPrefixBoundary.boundaryCount S = lower) ∧ (∃ S ∈ family, FixedWeightPrefixBoundary.boundaryCount S = upper) := by sorry
