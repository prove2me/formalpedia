-- Prove2me | Theorems.hex_6e.hex_a1.Thm_GlobalTheory_PadicMvPowerSeriesExt_eq_zero_of_forall_pow_dvd
-- name    : GlobalTheory.PadicMvPowerSeriesExt.eq_zero_of_forall_pow_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:22:38.405653+00:00
-- url     : https://prove2.me/theorems/6ea11f9a-c7ef-58fb-a663-478e6d90fc1c
-- title:
--   Padic Mv Power Series Ext: eq zero of forall pow dvd
-- statement:
--   The Padic Mv Power Series Ext construction uses the eq zero of forall pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousMvPowerSeriesAlgHomExt.lean#L7-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousMvPowerSeriesAlgHomExt.lean#L7-L23

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_75.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousMvPowerSeriesAlgHomExt
import Theorems.hex_3d.hex_36.Thm_GlobalTheory_QLog_IsFrame_eq_zero_of_forall_pow_dvd
import Theorems.hex_1e.hex_8d.Thm_Reformulated_AutPerF_eq_zero_of_forall_pow_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PadicMvPowerSeriesExt

theorem GlobalTheory.PadicMvPowerSeriesExt.eq_zero_of_forall_pow_dvd (p : ℕ) (O : Type) [CommRing O]
    [IsHausdorff (Ideal.span {(p : O)}) O] (A : Type) [CommRing A] [Algebra O A]
    [Module.Projective O A] (x : A) (hx : ∀ m : ℕ, (p : A) ^ m ∣ x) : x = 0 := by sorry
