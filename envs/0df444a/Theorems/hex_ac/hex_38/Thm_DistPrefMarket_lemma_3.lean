-- Prove2me | Theorems.hex_ac.hex_38.Thm_DistPrefMarket_lemma_3
-- name    : DistPrefMarket.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:22.186917+00:00
-- url     : https://prove2.me/theorems/ac381847-243d-5464-8934-31f6f503945b
-- title:
--   Lemma 3 — matroid quotient iff universal greedy-basis inclusion
-- statement:
--   For two finite matroids on the same ground set, the first is a quotient of the second if and only if its greedy basis is contained in the second's greedy basis for every strict priority ranking.
--
--   Differences from the source:
--   - generalization: the common finite ground set may be an explicit subset of a larger finite carrier; taking it to be the whole carrier recovers the source.
-- source:
--   arXiv:2602.08035v3, Lemma 3, p. 39, PDF 39

import Definitions.hex_35.hex_76.Def_DistPrefMarket_FiniteMatroid

namespace DistPrefMarket

/-- Lemma 3 (arXiv:2602.08035v3, p. 39): quotient is equivalent to inclusion of greedy
bases for every priority ranking. -/
theorem lemma_3 {E : Type*} [Fintype E] [DecidableEq E] (Mc Md : FiniteMatroid E)
    (hground : Mc.ground = Md.ground) :
    IsMatroidQuotient Mc Md ↔
      ∀ π : LinearOrder E, greedyBasis Mc π ⊆ greedyBasis Md π := by sorry

end DistPrefMarket
