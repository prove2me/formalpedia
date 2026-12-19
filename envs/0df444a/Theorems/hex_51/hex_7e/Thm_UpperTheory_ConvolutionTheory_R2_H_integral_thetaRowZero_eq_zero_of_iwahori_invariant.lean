-- Prove2me | Theorems.hex_51.hex_7e.Thm_UpperTheory_ConvolutionTheory_R2_H_integral_thetaRowZero_eq_zero_of_iwahori_invariant
-- name    : UpperTheory.ConvolutionTheory.R2.H.integral_thetaRowZero_eq_zero_of_iwahori_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:56:08.937096+00:00
-- url     : https://prove2.me/theorems/517e901c-4d9f-5517-aa9d-6dc7d9603d16
-- title:
--   H: integral theta Row Zero eq zero of iwahori invariant
-- statement:
--   The H construction uses the integral theta Row Zero eq zero of iwahori invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/IntegralThetaRowZeroEqZeroOfIwahoriInvariant.lean#L275-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/IntegralThetaRowZeroEqZeroOfIwahoriInvariant.lean#L275-L363

import Definitions.hex_08.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SplitAt
import Definitions.hex_36.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_HatSt
import Definitions.hex_f5.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_WWMulCube
import Definitions.hex_15.hex_38.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SlZero
import Definitions.hex_92.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_Imports
import Definitions.hex_16.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_RightInv
import Definitions.hex_47.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_JExExists
import Definitions.hex_85.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SgLaws
import Definitions.hex_54.hex_87.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_1f.hex_33.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_IntegralThetaRowZeroEqZeroOfIwahoriInvariant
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
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.H.T0

theorem UpperTheory.ConvolutionTheory.R2.H.integral_thetaRowZero_eq_zero_of_iwahori_invariant :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) (M : Meas F) (v : P F) (ϖ : (Kv v)ˣ), IsU ϖ → Gd D.δ v → Aniso D.δ v → ∀ j, IsJ v j →
      ∀ (f : G1 F → ℂ) (φ : S4 F), (∀ γ g, f (ratS F γ * g) = f g) →
      (∀ g (x : Matrix.SpecialLinearGroup (Fin 2) (Kv v)), IsInt (x 0 0) → IsInt (x 1 1) → IsInt (((ϖ⁻¹ : (Kv v)ˣ) : Kv v) * x 0 1) → IsInt ((ϖ : Kv v) * x 1 0) →
        f (g * j x) = f g) →
      IntegrableOn (fun g => f g * ThRow 0 0 (W.Om g φ).1) M.D M.μ → ∫ g in M.D, f g * ThRow 0 0 (W.Om g φ).1 ∂M.μ = 0 := by sorry
