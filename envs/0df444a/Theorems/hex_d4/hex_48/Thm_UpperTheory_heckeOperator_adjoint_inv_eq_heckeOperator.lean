-- Prove2me | Theorems.hex_d4.hex_48.Thm_UpperTheory_heckeOperator_adjoint_inv_eq_heckeOperator
-- name    : UpperTheory.heckeOperator_adjoint_inv_eq_heckeOperator
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:05:22.893216+00:00
-- url     : https://prove2.me/theorems/d448432d-43ba-536e-b7bc-b2af0de0eb39
-- title:
--   Upper Theory: hecke Operator adjoint inv eq hecke Operator
-- statement:
--   The Upper Theory construction uses the hecke Operator adjoint inv eq hecke Operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/HeckeOperatorAdjointInvEqHeckeOperator.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/HeckeOperatorAdjointInvEqHeckeOperator.lean#L14-L46

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_8f.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_HopOloc
import Definitions.hex_5b.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OlocEx
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_c3.hex_d3.Def_Development_AutomorphicArithmetic_AdelicGluing_HeckeOperatorAdjointInvEqHeckeOperator
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint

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

theorem UpperTheory.heckeOperator_adjoint_inv_eq_heckeOperator :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K) (J : Subgroup (GL (Fin n) (w.adicCompletion K))),
          IsOpen (J : Set (GL (Fin n) (w.adicCompletion K))) → IsCompact (J : Set (GL (Fin n) (w.adicCompletion K))) →
          ∀ x : GL (Fin n) (w.adicCompletion K), ContinuousLinearMap.adjoint (Hop μ w J x⁻¹) = Hop μ w J x := by sorry
