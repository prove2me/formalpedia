-- Prove2me | Theorems.hex_9d.hex_14.Thm_UpperTheory_ideleCovering_lintegral_eq_const_mul_haar
-- name    : UpperTheory.ideleCovering_lintegral_eq_const_mul_haar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T01:07:32.413223+00:00
-- url     : https://prove2.me/theorems/9d1409e3-eb83-5fe7-b1b4-36ea70d9492d
-- title:
--   Upper Theory: idele Covering lintegral eq const mul haar
-- statement:
--   The Upper Theory construction uses the idele Covering lintegral eq const mul haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IdeleCoveringLintegralEqConstMulHaar.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IdeleCoveringLintegralEqConstMulHaar.lean#L97-L105

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_40.hex_af.Def_Development_AutomorphicArithmetic_WhittakerHecke_RealIdeleMulAbsContinuousAndUnitAbsEqOne
import Definitions.hex_96.hex_db.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsRatIdeleEqExpUnitPrincipal
import Definitions.hex_07.hex_f6.Def_Development_AutomorphicArithmetic_WhittakerHecke_IsCompactIntegralIdeleUnitsAndAbsEqOne
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdeleCoveringLintegralEqConstMulHaar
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)

theorem UpperTheory.ideleCovering_lintegral_eq_const_mul_haar :
    ∀ U : UMeas, ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ h : IdeleGroup ℚ → ℝ≥0∞, Measurable h →
        ∫⁻ t : ℝ, ∫⁻ u, ∑' α : ℚˣ, h (Un.cov t u α) ∂U.υ = c * ∫⁻ y, h y ∂(ideleMeasure ℚ) := by sorry
