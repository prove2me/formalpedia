-- Prove2me | Theorems.hex_94.hex_9f.Thm_ThreeSum_LightPrimePool_values_toFinset
-- name    : ThreeSum.LightPrimePool.values_toFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:03:34.877717+00:00
-- url     : https://prove2.me/theorems/949fb167-db25-4432-9bb1-fe8e05053d0b
-- title:
--   Light Prime Pool: values to Finset
-- statement:
--   The Light Prime Pool construction uses the values to Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightPrimePool.lean#L94-L96
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightPrimePool.lean#L94-L96

import Definitions.hex_1d.hex_36.Def_Submission_ThreeSum_LightPrimality
import Definitions.hex_f2.hex_33.Def_Submission_ThreeSum_PrimeDensity
import Definitions.hex_e4.hex_e4.Def_Submission_ThreeSum_WeightedScore
import Mathlib.NumberTheory.Bertrand
import Definitions.hex_21.hex_29.Def_Submission_ThreeSum_LightPrimePool
set_option autoImplicit false
open ThreeSum ThreeSum.LightPrimePool
open Light
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem ThreeSum.LightPrimePool.values_toFinset (y : ℕ) : (values y).toFinset = PrimeDensity.candidates y := by sorry
