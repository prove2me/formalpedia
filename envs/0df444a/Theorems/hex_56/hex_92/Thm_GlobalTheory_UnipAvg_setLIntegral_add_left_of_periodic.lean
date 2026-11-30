-- Prove2me | Theorems.hex_56.hex_92.Thm_GlobalTheory_UnipAvg_setLIntegral_add_left_of_periodic
-- name    : GlobalTheory.UnipAvg.setLIntegral_add_left_of_periodic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:11:05.545606+00:00
-- url     : https://prove2.me/theorems/56923ff7-abb7-505e-9985-548ea73e01e0
-- title:
--   Unip Avg: set LIntegral add left of periodic
-- statement:
--   The Unip Avg construction uses the set LIntegral add left of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SetLIntegralAverageAbelianQuotient.lean#L60-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SetLIntegralAverageAbelianQuotient.lean#L60-L72

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_fd.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetLIntegralAverageAbelianQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.UnipAvg

theorem GlobalTheory.UnipAvg.setLIntegral_add_left_of_periodic {A : Type*} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd₂ A]
    (ν : Measure A) [ν.IsAddLeftInvariant] (A₀ : AddSubgroup A) [Countable A₀] {D : Set A}
    (hD : IsAddFundamentalDomain A₀ D ν) (f : A → ℝ≥0∞) (hf : ∀ b ∈ A₀, ∀ y, f (b + y) = f y) (t : A) :
    ∫⁻ y in D, f (t + y) ∂ν = ∫⁻ y in D, f y ∂ν := by sorry
