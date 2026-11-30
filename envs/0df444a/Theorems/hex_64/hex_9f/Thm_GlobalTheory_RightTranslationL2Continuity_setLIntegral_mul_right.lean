-- Prove2me | Theorems.hex_64.hex_9f.Thm_GlobalTheory_RightTranslationL2Continuity_setLIntegral_mul_right
-- name    : GlobalTheory.RightTranslationL2Continuity.setLIntegral_mul_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:01:45.233939+00:00
-- url     : https://prove2.me/theorems/649f5569-0904-4f07-8eb8-0f36e7e5844d
-- title:
--   Right Translation L2 Continuity: set LIntegral mul right
-- statement:
--   The Right Translation L2 Continuity construction uses the set LIntegral mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainFlowIntegralIdentity.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainFlowIntegralIdentity.lean#L10-L33

import Mathlib
import Definitions.hex_ef.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainFlowIntegralIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.RightTranslationL2Continuity
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]

theorem GlobalTheory.RightTranslationL2Continuity.setLIntegral_mul_right (μ : Measure H) [μ.IsHaarMeasure] (Γ : Subgroup H) [Countable Γ]
    {𝓕 : Set H} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (F : H → ℝ≥0∞)
    (hF : ∀ g ∈ Γ, ∀ x, F (g * x) = F x) (h : H) :
    ∫⁻ x in 𝓕, F (x * h) ∂μ = (Measure.modularCharacterFun h : ℝ≥0∞) * ∫⁻ x in 𝓕, F x ∂μ := by sorry
