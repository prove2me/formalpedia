-- Prove2me | Theorems.hex_d1.hex_15.Thm_UpperTheory_integral_tsum_rowSection_eq_zero_of_constantTerm_eq_zero
-- name    : UpperTheory.integral_tsum_rowSection_eq_zero_of_constantTerm_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:03:29.689778+00:00
-- url     : https://prove2.me/theorems/d115dedc-6df1-575c-848e-c5151219a67e
-- title:
--   Upper Theory: integral tsum row Section eq zero of constant Term eq zero
-- statement:
--   The Upper Theory construction uses the integral tsum row Section eq zero of constant Term eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnipotentInvariants/IntegralTsumRowSectionEqZeroOfConstantTermEqZero.lean#L168-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnipotentInvariants/IntegralTsumRowSectionEqZeroOfConstantTermEqZero.lean#L168-L199

import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Definitions.hex_25.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_RowCosets
import Definitions.hex_4c.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_SumSide
import Definitions.hex_31.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousQuaternaryQuadraticForm
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_c1.hex_a5.Def_Development_AutomorphicArithmetic_UnipotentInvariants_IntegralTsumRowSectionEqZeroOfConstantTermEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ENNReal

theorem UpperTheory.integral_tsum_rowSection_eq_zero_of_constantTerm_eq_zero :
    ∀ {E : Type} [Field E] [NumberField E] (N : MeasE E) (σ : {r : Fin 2 → E // r ≠ 0} → Matrix.SpecialLinearGroup (Fin 2) E) (A c : G1 E → ℂ), M.RowSec σ → Measurable A → Measurable c → (∀ b x, A (nU b * x) = A x) → (∀ γ x, c (ratS E γ * x) = c x) → (∀ x, ∫ b in fundamentalSet E, c (nU b * x) ∂(adeleMeasure E) = 0) → (∫⁻ x in N.D, ∑' r, ‖A (ratS E (σ r) * x) * c x‖ₑ ∂N.μ) ≠ ⊤ → ∫ x in N.D, ∑' r, A (ratS E (σ r) * x) * c x ∂N.μ = 0 := by sorry
