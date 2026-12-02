-- Prove2me | Theorems.hex_7a.hex_23.Thm_GlobalTheory_SW_Repro_exists_mean
-- name    : GlobalTheory.SW.Repro.exists_mean
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:13:02.883938+00:00
-- url     : https://prove2.me/theorems/7a23b541-1e2c-52cd-8a4f-796894e6d963
-- title:
--   Repro: exists mean
-- statement:
--   The Repro construction uses the exists mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SetIntegralCompOfStable.lean#L24-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SetIntegralCompOfStable.lean#L24-L103

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_72.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianKernelIntegrableOnThinSlabStatement
import Definitions.hex_19.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighestStatement
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SetIntegralCompOfStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Repro

theorem GlobalTheory.SW.Repro.exists_mean {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V]
    [BorelSpace V] (ν : Measure V) [SFinite ν] {U S : Set V} (hU : IsOpen U) (hS : IsOpen S)
    (hSU : S ⊆ U) (A : K → V → V) (hA : Continuous (Function.uncurry A))
    (hAd : ∀ t, Differentiable ℂ (A t)) (hmul : ∀ s t x, A (t * s) x = A t (A s x))
    (hAU : ∀ t x, x ∈ U → A t x ∈ U) (hAS : ∀ t x, A t x ∈ S ↔ x ∈ S)
    (hν : ∀ t, MeasurePreserving (A t) ν ν) (χ : K → ℂ) (hχ : Continuous χ)
    (hχ1 : ∀ t, ‖χ t‖ = 1) (hχm : ∀ s t, χ (t * s) = χ t * χ s)
    (k F : V → ℂ) (hk : IntegrableOn k S ν) (hkA : ∀ t, ∀ x ∈ S, k (A t x) * χ t = k x)
    (hF : DifferentiableOn ℂ F U) (C : ℝ) (hC : ∀ x ∈ S, ‖F x‖ ≤ C) :
    ∃ G : V → ℂ, DifferentiableOn ℂ G U ∧ (∀ s x, G (A s x) = χ s * G x) ∧
      (∀ x y c, (∀ t, F (A t y) = c * F (A t x)) → G y = c * G x) ∧
      (∀ x, (∀ t, F (A t x) = χ t * F x) → G x = F x) ∧
      ∫ x in S, k x * G x ∂ν = ∫ x in S, k x * F x ∂ν := by sorry
