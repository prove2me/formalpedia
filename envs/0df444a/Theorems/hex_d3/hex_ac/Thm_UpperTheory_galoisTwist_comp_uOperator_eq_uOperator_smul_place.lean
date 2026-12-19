-- Prove2me | Theorems.hex_d3.hex_ac.Thm_UpperTheory_galoisTwist_comp_uOperator_eq_uOperator_smul_place
-- name    : UpperTheory.galoisTwist_comp_uOperator_eq_uOperator_smul_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:54:50.338605+00:00
-- url     : https://prove2.me/theorems/d3ace251-f008-5b37-bd39-b2977fd2bd0c
-- title:
--   Upper Theory: galois Twist comp u Operator eq u Operator smul place
-- statement:
--   The Upper Theory construction uses the galois Twist comp u Operator eq u Operator smul place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/GaloisTwistCompUOperatorEqUOperatorSmulPlace.lean#L110-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/GaloisTwistCompUOperatorEqUOperatorSmulPlace.lean#L110-L164

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_b5.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TwistUnitary
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_8b.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_UiwPow
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_17.hex_72.Def_Development_AutomorphicArithmetic_AdelicGluing_ExistsGaloisTransportLocalGLPreservingIwahori
import Definitions.hex_4a.hex_98.Def_Development_AutomorphicArithmetic_AdelicGluing_GalTwistFinProjEqOfGalAdFinEmbEq
import Definitions.hex_c0.hex_13.Def_Development_AutomorphicArithmetic_AdelicGluing_GaloisTwistCompUOperatorEqUOperatorSmulPlace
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

theorem UpperTheory.galoisTwist_comp_uOperator_eq_uOperator_smul_place :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E) (n : ℕ), 0 < n →
          ∀ (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (θ : Twist μ), IsGalTwist σ θ → ∀ (w : Pl E) (ν : Fin n → ℤ),
            θ.U ∘L Uiw μ w ν = Uiw μ (σ • w) ν ∘L θ.U := by sorry
