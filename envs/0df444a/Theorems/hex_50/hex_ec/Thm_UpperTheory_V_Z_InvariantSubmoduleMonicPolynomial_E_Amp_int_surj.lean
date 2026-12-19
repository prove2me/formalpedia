-- Prove2me | Theorems.hex_50.hex_ec.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_E_Amp_int_surj
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.int_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:39:06.824841+00:00
-- url     : https://prove2.me/theorems/50ec0f2d-0bc6-5da6-bfbd-9b2aef612a99
-- title:
--   Amp: int surj
-- statement:
--   The Amp construction uses the int surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/AmpGrp.lean#L36-L46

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

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E.Amp.int_surj {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    (α : Measure A) [IsProbabilityMeasure α] [α.IsMulRightInvariant] (κ : Measure K) [IsProbabilityMeasure κ] [κ.IsMulLeftInvariant]
    (s : A → K) (hs : Continuous s) (hm : ∀ x y, s (x * y) = s x * s y) (ho : Function.Surjective s) {f : K → ℂ} (hf : Continuous f) :
    ∫ k, f k ∂κ = ∫ x, f (s x) ∂α := by sorry
