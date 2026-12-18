-- Prove2me | Theorems.hex_93.hex_89.Thm_ChoresWMMS_claim_2
-- name    : ChoresWMMS.claim_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:14.600598+00:00
-- url     : https://prove2.me/theorems/938905a7-44fe-5548-8800-2e8065f52b7c
-- title:
--   Claim 2 — every bundle of Algorithm 1 costs at most 3w_i
-- statement:
--   On a canonical instance, for every run of Algorithm 1 (any tie-breaking) and every agent $a$, the bundle of items $a$ receives costs her at most $3w_a$.
--
--   Differences from the source:
--   - encoding: the allocation computed by Algorithm 1 (remaining ties broken arbitrarily) → every run own satisfying IsAlgorithm1Run (all tie-breaks); an item whose N_h is empty stays unallocated (own e = none); reason: arbitrary tie-breaks are universally quantified; the paper proves N_h is never empty, so the convention only fixes a case the paper excludes
-- source:
--   arXiv:2510.06581v2, Claim 2, p. 9

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

/-- Claim 2 (arXiv:2510.06581v2, p. 9): on a canonical instance, every bundle built by
Algorithm 1 (any tie-breaking) costs its owner at most `3 w_i`. -/
theorem claim_2 {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) (a : Fin n) :
    I.cost a (bundleAfter own m a) ≤ 3 * I.w a := by sorry

end ChoresWMMS
