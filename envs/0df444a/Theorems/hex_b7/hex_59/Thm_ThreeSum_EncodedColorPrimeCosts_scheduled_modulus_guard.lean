-- Prove2me | Theorems.hex_b7.hex_59.Thm_ThreeSum_EncodedColorPrimeCosts_scheduled_modulus_guard
-- name    : ThreeSum.EncodedColorPrimeCosts.scheduled_modulus_guard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:38:38.986441+00:00
-- url     : https://prove2.me/theorems/b759310c-5f5e-42f2-95cc-3c43eed36cf7
-- title:
--   Encoded Color Prime Costs: scheduled modulus guard
-- statement:
--   The Encoded Color Prime Costs construction uses the scheduled modulus guard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/EncodedColorPrimeCosts.lean#L85-L91
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/EncodedColorPrimeCosts.lean#L85-L91

import Definitions.hex_4c.hex_69.Def_Submission_ThreeSum_LightEncodedColorPrime
import Definitions.hex_b2.hex_97.Def_Submission_ThreeSum_EncodedColorPrimeCosts
import Theorems.hex_2c.hex_72.Thm_ThreeSum_BandScales_bandSize_pos

set_option autoImplicit false
open ThreeSum ThreeSum.EncodedColorPrimeCosts
open Light Scales BandScales CostLedger ArithmeticStageBounds

theorem ThreeSum.EncodedColorPrimeCosts.scheduled_modulus_guard {n : ℕ} {A B C : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)}
    (hR : 4 ≤ radix n) :
    4*LightEncodedColorPrime.moduli A B C (bandSize n) (bandSize_pos n) hsA hsB hsC (primeWindow n)
      (LightBandPrimeDepth.depth (radix n) (primeWindow n)) ≤ radix n := by sorry
