-- Prove2me | Theorems.hex_73.hex_2c.Thm_UpperTheory_ConvolutionTheory_Tf_finTens
-- name    : UpperTheory.ConvolutionTheory.Tf.finTens
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:23:58.718203+00:00
-- url     : https://prove2.me/theorems/732ca08c-1605-53ac-977e-505818190f87
-- title:
--   Tf: fin Tens
-- statement:
--   The Tf construction uses the fin Tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/FinTens.lean#L86-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/FinTens.lean#L86-L234

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_PrjFix
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_ab.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HomConv
import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_1c.hex_59.Def_Development_AutomorphicArithmetic_LocalTestFunctions_ExistsCompactOpenBiinvariantOfTest
import Definitions.hex_85.hex_34.Def_Development_AutomorphicArithmetic_LocalTestFunctions_LocalOperatorCompRhoLEqOfRightInvariant
import Definitions.hex_bd.hex_fe.Def_Development_AutomorphicArithmetic_LocalTestFunctions_LocalOperatorCommuteRhoFOfTrivialAtPlace
import Definitions.hex_47.hex_38.Def_Development_AutomorphicArithmetic_LocalTestFunctions_IntegratedRightRegularEqLocalOperator
import Definitions.hex_fd.hex_3d.Def_Development_AutomorphicArithmetic_LocalTestFunctions_ExistsOpenCompactLevelSubgroup
import Definitions.hex_24.hex_97.Def_Development_AutomorphicArithmetic_LocalTestFunctions_IndicatorLevelEqProdLocalIndicator
import Definitions.hex_a0.hex_2c.Def_Development_AutomorphicArithmetic_LocalTestFunctions_FinprodLocalEqIndicatorMulProd
import Definitions.hex_d7.hex_0a.Def_Development_AutomorphicArithmetic_LocalTestFunctions_IndicatorIntegralAwayMulLocalEmbedding
import Definitions.hex_e1.hex_c2.Def_Development_AutomorphicArithmetic_LocalTestFunctions_CompProjFixedLevelEqOfLocalInvariance
import Definitions.hex_1b.hex_04.Def_Development_AutomorphicArithmetic_LocalTestFunctions_ExistsTestFunctionIntegralProdLocalFactors
import Definitions.hex_f8.hex_30.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_FinTens
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise

theorem UpperTheory.ConvolutionTheory.Tf.finTens :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (m : Measure (AdelicGLn.FiniteAdelicGL K n)) [m.IsHaarMeasure] (r : ℕ) (w : Fin r → Pl K), Function.Injective w →
      ∀ (f : ∀ v : Pl K, Gw n v → ℂ), (∀ i, Test (f (w i))) →
      (∀ v, v ∉ Set.range w → f v = (GLnLocal.integralGL (v.adicCompletion K) n : Set (Gw n v)).indicator 1) →
      ∃ e : TF K n, (∀ h, e h = ∏ᶠ v, f v (finAt v (finEmb K n h))) ∧
        (∃ U : Subgroup (AdelicGLn.FiniteAdelicGL K n), IsOpen (U : Set (AdelicGLn.FiniteAdelicGL K n)) ∧ ∀ u ∈ U, ∀ h, e (u * h) = e h ∧ e (h * u) = e h) ∧
        ∀ [∀ i, MeasurableSpace (Gw n (w i))] [∀ i, BorelSpace (Gw n (w i))] (mw : ∀ i, Measure (Gw n (w i))),
          (∀ i, (mw i).IsHaarMeasure) → (∀ i, mw i (GLnLocal.integralGL ((w i).adicCompletion K) n) = 1) →
          ∀ T : Fin r → LL μ →L[ℂ] LL μ, (∀ i, IsOloc μ (w i) (mw i) (f (w i)) (T i)) →
          ∀ US : Subgroup (AdelicGLn.FiniteAdelicGL K n), (∀ h, h ∈ US ↔ h ∈ AdelicGLn.integralFiniteGL K n ∧ ∀ i, finAt (w i) (finEmb K n h) = 1) →
            Ofin μ m e = ((m.real (AdelicGLn.integralFiniteGL K n) : ℝ) : ℂ) • ((List.ofFn T).prod ∘L prj (fixF μ US)) := by sorry
