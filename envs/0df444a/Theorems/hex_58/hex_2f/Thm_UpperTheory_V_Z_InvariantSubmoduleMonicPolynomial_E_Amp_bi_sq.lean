-- Prove2me | Theorems.hex_58.hex_2f.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_E_Amp_bi_sq
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.bi_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:39:38.443221+00:00
-- url     : https://prove2.me/theorems/582f5e1e-abc9-577b-857b-ade57545f6c5
-- title:
--   Amp: bi sq
-- statement:
--   The Amp construction uses the bi sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L182-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L182-L203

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

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.bi_sq [κ.IsMulLeftInvariant] {e : K → ℂ} (he : Continuous e) (hs : ∀ k, e k⁻¹ = conj (e k)) {b : G → ℂ} (hb : Continuous b)
    (hc : HasCompactSupport b) (hf : ec κ e b = b) (g : G) :
    ∫ k : K, e k * cv ν b (fun x => conj (b x⁻¹)) ((k : G)⁻¹ * g) ∂κ = cv ν b (fun x => conj (b x⁻¹)) g ∧
      ∫ k : K, cv ν b (fun x => conj (b x⁻¹)) (g * (k : G)⁻¹) * e k ∂κ = cv ν b (fun x => conj (b x⁻¹)) g := by sorry
