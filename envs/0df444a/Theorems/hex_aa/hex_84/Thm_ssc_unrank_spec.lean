-- Prove2me | Theorems.hex_aa.hex_84.Thm_ssc_unrank_spec
-- name    : ssc_unrank_spec
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:37.621079+00:00
-- url     : https://prove2.me/theorems/aa842249-8258-5ba3-9ad2-ccbdb012255b
-- title:
--   The ranked subset decoder rejects exactly the out-of-range indices
-- statement:
--   Every index less than $\binom nk$ decodes to a $k$-subset of $[n]$ with that same rank. Indices at least $\binom nk$ are rejected. Together with the encoding direction this gives the fixed-cardinality block bijection used in both sparse reductions.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Sections 4.2 and 5.2, fixed-size block encodings, p. 9

import Definitions.hex_ac.hex_0a.Def_SscSubsetCode

theorem ssc_unrank_spec (n k j : ℕ) :
    (∀ hj : j < n.choose k, ∃ S : Finset ℕ, Ssc.unrank n k j = some S ∧
      S ⊆ Finset.range n ∧ S.card = k ∧ Ssc.subsetRank n k S = j) ∧
    (n.choose k ≤ j → Ssc.unrank n k j = none) := by sorry
