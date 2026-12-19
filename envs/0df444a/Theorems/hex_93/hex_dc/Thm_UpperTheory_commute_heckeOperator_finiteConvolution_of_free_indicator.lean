-- Prove2me | Theorems.hex_93.hex_dc.Thm_UpperTheory_commute_heckeOperator_finiteConvolution_of_free_indicator
-- name    : UpperTheory.commute_heckeOperator_finiteConvolution_of_free_indicator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:08:11.899106+00:00
-- url     : https://prove2.me/theorems/93dc2595-a2e7-5f90-bac3-8beb1bb0150a
-- title:
--   Upper Theory: commute hecke Operator finite Convolution of free indicator
-- statement:
--   The Upper Theory construction uses the commute hecke Operator finite Convolution of free indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/CommuteHeckeOperatorFiniteConvolutionOfFreeIndic.lean#L46-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/CommuteHeckeOperatorFiniteConvolutionOfFreeIndic.lean#L46-L90

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_fc.hex_1b.Def_Development_AutomorphicArithmetic_AdelicGluing_OfinDoubleCosetIndicatorEqHop
import Definitions.hex_c3.hex_d3.Def_Development_AutomorphicArithmetic_AdelicGluing_HeckeOperatorAdjointInvEqHeckeOperator
import Definitions.hex_54.hex_d3.Def_Development_AutomorphicArithmetic_AdelicGluing_CommuteHeckeOperatorFiniteConvolutionOfFreeIndic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

theorem UpperTheory.commute_heckeOperator_finiteConvolution_of_free_indicator :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → ∀ (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (m : Measure (AdelicGLn.FiniteAdelicGL K n)) [m.IsHaarMeasure]
          (w : Pl K) (J : Subgroup (GL (Fin n) (w.adicCompletion K))), IsOpen (J : Set (GL (Fin n) (w.adicCompletion K))) → IsCompact (J : Set (GL (Fin n) (w.adicCompletion K))) →
          ∀ (x : GL (Fin n) (w.adicCompletion K)) (r : AdelicGLn.FiniteAdelicGL K n → ℂ), Free w r → ∀ e₀ : TF K n,
            (∀ y, e₀ y = r y * (J : Set (GL (Fin n) (w.adicCompletion K))).indicator 1 (cf w y)) → Commute (Hop μ w J x) (Ofin μ m e₀) := by sorry
