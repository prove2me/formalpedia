-- Prove2me | Theorems.hex_9c.hex_87.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_E_Amp_avg_near
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.avg_near
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:39:18.928545+00:00
-- url     : https://prove2.me/theorems/9c87804d-c7a0-5935-aca7-5675b87a448f
-- title:
--   Amp: avg near
-- statement:
--   The Amp construction uses the avg near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L205-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L205-L216

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
import Definitions.hex_71.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriHeckeInjectivity_AmpGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology UpperTheory.ConvolutionTheory.L1
open scoped ComplexConjugate Pointwise
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {K : Subgroup G} [CompactSpace K]
attribute [local instance] UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp._p2m_local_instance_febc6e5456_99
variable (κ : Measure K) [IsProbabilityMeasure κ] (ν : Measure G) [ν.IsHaarMeasure]

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.avg_near {β : G → ℝ} (hβ : Continuous β) (hc : HasCompactSupport β) (h0 : ∀ x, 0 ≤ β x) {T : G → ℂ} (hT : Continuous T)
    {c : ℂ} {r : ℝ} (h : ∀ y, β y ≠ 0 → ‖T y - c‖ ≤ r) :
    ‖∫ y, (β y : ℂ) * T y ∂ν - (∫ y, β y ∂ν : ℝ) * c‖ ≤ (∫ y, β y ∂ν) * r := by sorry
