-- Prove2me | Theorems.hex_8a.hex_91.Thm_UpperTheory_ConvolutionTheory_R2_D_actMat
-- name    : UpperTheory.ConvolutionTheory.R2.D.actMat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:55:42.029909+00:00
-- url     : https://prove2.me/theorems/8a9180e3-e91d-5656-9493-94bcd5d4e677
-- title:
--   D: act Mat
-- statement:
--   The D construction uses the act Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/ActMat.lean#L236-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/ActMat.lean#L236-L253

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_a7.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_ActMat
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4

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
open scoped GroundTheory.Global.AdeleBaseChange
open UpperTheory.ConvolutionTheory.R2.D.actionMatrixCoordinates

theorem UpperTheory.ConvolutionTheory.R2.D.actMat :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E), ∃ ρ : GL (Fin 2) (A E) →* GL (Fin 4) (A F), (∀ h v, D.act h v = (ρ h).val *ᵥ v) ∧
    (∀ h v, q4 D.δ (D.act h v) = (nu F h : A F) * q4 D.δ v) ∧ ∀ h v v', B4 D.δ (D.act h v) (D.act h v') = (nu F h : A F) * B4 D.δ v v' := by sorry
