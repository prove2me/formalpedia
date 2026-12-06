-- Prove2me | Theorems.hex_6c.hex_0d.Thm_ssc_ranked_subsets
-- name    : ssc_ranked_subsets
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:37.307817+00:00
-- url     : https://prove2.me/theorems/6c0d6dca-0b11-5bf5-ac95-55cfef4ad6a9
-- title:
--   Ranked fixed-size subsets decode back to the original subset
-- statement:
--   An explicit colexicographic rank maps every $k$-subset of $[n]$ into $[0,\binom nk)$, and the recursive binomial decoder reconstructs that subset. The functions handle empty blocks and zero selected elements.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Sections 4.2 and 5.2, fixed-size block encodings, p. 9

import Definitions.hex_ac.hex_0a.Def_SscSubsetCode

theorem ssc_ranked_subsets (n k : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range n) (hk : S.card = k) :
    Ssc.subsetRank n k S < n.choose k ∧ Ssc.unrank n k (Ssc.subsetRank n k S) = some S := by sorry
