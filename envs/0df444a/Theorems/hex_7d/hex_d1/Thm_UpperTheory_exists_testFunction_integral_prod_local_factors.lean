-- Prove2me | Theorems.hex_7d.hex_d1.Thm_UpperTheory_exists_testFunction_integral_prod_local_factors
-- name    : UpperTheory.exists_testFunction_integral_prod_local_factors
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T02:21:24.162201+00:00
-- url     : https://prove2.me/theorems/7dd1e270-18cb-5835-912d-76294ce649c5
-- title:
--   Upper Theory: exists test Function integral prod local factors
-- statement:
--   The Upper Theory construction uses the exists test Function integral prod local factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalTestFunctions/ExistsTestFunctionIntegralProdLocalFactors.lean#L15-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalTestFunctions/ExistsTestFunctionIntegralProdLocalFactors.lean#L15-L86

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_PrjFix
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_ab.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HomConv
import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_b1.hex_ca.Def_Development_AutomorphicArithmetic_LocalTestFunctions_ExistsTestFunctionIntegralLocalFactor
import Definitions.hex_1b.hex_04.Def_Development_AutomorphicArithmetic_LocalTestFunctions_ExistsTestFunctionIntegralProdLocalFactors
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_6a.hex_62.Thm_UpperTheory_ConvolutionTheory_Tf_locEmb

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

theorem UpperTheory.exists_testFunction_integral_prod_local_factors :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (m : Measure (AdelicGLn.FiniteAdelicGL K n)) [m.IsHaarMeasure] (r : ℕ) (w : Fin r → Pl K),
          Function.Injective w → ∀ [∀ i, MeasurableSpace (Gw n (w i))] [∀ i, BorelSpace (Gw n (w i))] (mw : ∀ i, Measure (Gw n (w i))) [∀ i, (mw i).IsHaarMeasure]
          (J : ∀ i, Subgroup (Gw n (w i))), (∀ i, CO (J i)) →
          ∀ (ψ : ∀ i, CompactlySupportedContinuousMap (Gw n (w i)) ℂ), (∀ i, ∀ k ∈ J i, ∀ x, ψ i (x * k) = ψ i x) →
          ∀ (R : AdelicGLn.FiniteAdelicGL K n → ℂ), (∀ i y x, R (AdelicGLn.localEmbedding (w i) y * x) = R x) →
          ∀ e₀ : TF K n, (∀ x, e₀ x = R x * ∏ i, (J i : Set (Gw n (w i))).indicator 1 (finAt (w i) (finEmb K n x))) →
          ∃ g : TF K n, (∀ x, g x = (∏ i, ((mw i).real (J i) : ℂ)) * (R x * ∏ i, ψ i (finAt (w i) (finEmb K n x)))) ∧
            (∫ x, g x ∂m = (∏ i, ∫ y, ψ i y ∂(mw i)) * ∫ x, e₀ x ∂m) ∧
            ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : UnitaryRep (AdelicGLn.FiniteAdelicGL K n) H),
              π.integrated m (UnitaryRep.ccToL1 m g) =
                (List.ofFn fun i => (π.compHom (AdelicGLn.localEmbedding (w i)) (UpperTheory.ConvolutionTheory.Tf.locEmb K n (w i)).1).integrated (mw i) (UnitaryRep.ccToL1 (mw i) (ψ i))).prod ∘L
                  π.integrated m (UnitaryRep.ccToL1 m e₀) := by sorry
