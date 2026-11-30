-- Prove2me | Theorems.hex_ce.hex_2c.Thm_ThreeSum_LightPrimeMinimum_score_congr
-- name    : ThreeSum.LightPrimeMinimum.score_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:51:42.270196+00:00
-- url     : https://prove2.me/theorems/ce2ce9b2-b5c6-470f-b25a-15ddef608f41
-- title:
--   Light Prime Minimum: score congr
-- statement:
--   The Light Prime Minimum construction uses the score congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightPrimeMinimum.lean#L43-L52
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightPrimeMinimum.lean#L43-L52

import Definitions.hex_74.hex_7d.Def_Submission_ThreeSum_LightWeightedScore
import Definitions.hex_45.hex_dd.Def_Submission_ThreeSum_LightMinimum
import Definitions.hex_51.hex_a8.Def_Submission_ThreeSum_LightPrimeMinimum
set_option autoImplicit false
open ThreeSum ThreeSum.LightPrimeMinimum
open Light WeightedScore
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem ThreeSum.LightPrimeMinimum.score_congr {primes : ℕ → ℕ} {s q nA nB nC : ℕ} {A A' B B' C C' : ℕ → ℤ}
    (ha : ∀ i < nA, A i = A' i) (hb : ∀ i < nB, B i = B' i)
    (hc : ∀ i < nC, C i = C' i) :
    score primes s q nA nB nC A B C = score primes s q nA nB nC A' B' C' := by sorry
