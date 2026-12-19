-- Prove2me | Theorems.hex_7b.hex_f7.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_E_Amp_idem_fin
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.idem_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:39:17.178549+00:00
-- url     : https://prove2.me/theorems/7bf7e21c-9c2a-5763-937e-b6a3fbc62d56
-- title:
--   Amp: idem fin
-- statement:
--   The Amp construction uses the idem fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L48-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L48-L90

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
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K]

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.idem_fin (κ : Measure K) [IsProbabilityMeasure κ] [κ.IsMulLeftInvariant] {e : K → ℂ} (he : Continuous e)
    (hi : ∀ k, ∫ h, e h * e (h⁻¹ * k) ∂κ = e k) :
    ∃ V : Submodule ℂ C(K, ℂ), FiniteDimensional ℂ V ∧ ∀ h : K, ∃ f ∈ V, ∀ k, f k = e (h * k) := by sorry
