-- Prove2me | Theorems.hex_d8.hex_5a.Thm_UpperTheory_ConvolutionTheory_R2_D_comm
-- name    : UpperTheory.ConvolutionTheory.R2.D.comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:10:27.610484+00:00
-- url     : https://prove2.me/theorems/d85a398f-3146-58da-8ebd-f68995744996
-- title:
--   D: comm
-- statement:
--   The D construction uses the comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/QuaternaryFourierConstMul.lean#L61-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/QuaternaryFourierConstMul.lean#L61-L118

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_ea.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_FtAct
import Definitions.hex_a7.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_ActMat
import Definitions.hex_ed.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_ImportsTer
import Definitions.hex_ea.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_QuaternaryFourierConstMul
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm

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
open UpperTheory.ConvolutionTheory.R2
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.D.comm :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E) (η : (A F)ˣ →* ℂˣ) (Om : G1 F →* Module.End ℂ (S4 F)) (L : GL (Fin 2) (A E) →* Module.End ℂ (S4 F)),
    (∀ z : (A E)ˣ, η (ideleNorm F E z) = 1) → (∀ b φ v, (Om (nU b) φ).1 v = ψ (b * q4 D.δ v) * φ.1 v) →
    (∀ (a : (A F)ˣ) φ v, (Om (mD a) φ).1 v = ((η a : ℂˣ) : ℂ) * ((ab a ^ 2 : ℝ) : ℂ) * φ.1 fun i => (a : A F) * v i) →
    (∀ φ v, (Om (wW F) φ).1 v = ft4 D.δ φ.1 v) →
    (∀ h φ v, (L h φ).1 v = (((ab (nu F h))⁻¹ : ℝ) : ℂ) * φ.1 (D.act h⁻¹ v)) →
    ∀ h g, L h * Om g = Om (cD (nu F h) g) * L h := by sorry
