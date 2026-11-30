-- Prove2me | Theorems.hex_d5.hex_d1.Thm_GlobalTheory_RightTranslationL2Continuity_tendsto_eLpNorm_mul_right_sub
-- name    : GlobalTheory.RightTranslationL2Continuity.tendsto_eLpNorm_mul_right_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:02:00.202701+00:00
-- url     : https://prove2.me/theorems/d5d1b3af-991d-4297-a2e5-bd6528888635
-- title:
--   Right Translation L2 Continuity: tendsto e Lp Norm mul right sub
-- statement:
--   The Right Translation L2 Continuity construction uses the tendsto e Lp Norm mul right sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainFlowIntegralIdentity.lean#L55-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainFlowIntegralIdentity.lean#L55-L205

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

theorem GlobalTheory.RightTranslationL2Continuity.tendsto_eLpNorm_mul_right_sub (μ : Measure H) [μ.IsHaarMeasure] (Γ : Subgroup H)
    [Countable Γ] (𝓕 : Set H) (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (γ : Multiplicative ℝ →* H)
    (hγ : Continuous γ) (f₁ : H → ℂ) (hf : Continuous f₁)
    (hinv : ∀ g ∈ Γ, ∀ x, f₁ (g * x) = f₁ x) (hint : IntegrableOn (fun x => ‖f₁ x‖ ^ 2) 𝓕 μ) :
    Tendsto (fun s : ℝ => eLpNorm (fun x => f₁ (x * γ (Multiplicative.ofAdd s)) - f₁ x) 2
      (μ.restrict 𝓕)) (𝓝 0) (𝓝 0) := by sorry
