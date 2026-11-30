-- Prove2me | Theorems.hex_79.hex_eb.Thm_GlobalTheory_MomN_measure_eq_of_moments
-- name    : GlobalTheory.MomN.measure_eq_of_moments
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:52:42.409606+00:00
-- url     : https://prove2.me/theorems/79eb6fb8-5699-575d-9aec-6c6a9f3f0b66
-- title:
--   Mom N: measure eq of moments
-- statement:
--   The Mom N construction uses the measure eq of moments property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeasureEqOfMoments.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MeasureEqOfMoments.lean#L10-L39

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_b9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMahlerExpansion
import Definitions.hex_48.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasureEqOfMoments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomN

theorem GlobalTheory.MomN.measure_eq_of_moments : ∀ (q : ℕ) [Fact q.Prime] (κ : Type) [Fintype κ]
    (μ μ' : C(κ → ℤ_[q], ℂ_[q]) →L[ℂ_[q]] ℂ_[q]),
    (∀ (k : ℕ) (j : Fin k → κ) (f : C(κ → ℤ_[q], ℂ_[q])),
      (∀ a, f a = ∏ l, zc (a (j l))) → μ f = μ' f) → μ = μ' := by sorry
