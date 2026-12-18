-- Prove2me | Theorems.hex_7d.hex_35.Thm_UpperTheory_ConvolutionTheory_R2_Dat_quadForm_act
-- name    : UpperTheory.ConvolutionTheory.R2.Dat.quadForm_act
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:19:19.161488+00:00
-- url     : https://prove2.me/theorems/7d35e430-7455-5afd-932a-7c70bf755ada
-- title:
--   Dat: quad Form act
-- statement:
--   The Dat construction uses the quad Form act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousQuaternaryQuadraticForm.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousQuaternaryQuadraticForm.lean#L120-L125

import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
import Definitions.hex_31.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousQuaternaryQuadraticForm
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E)
open UpperTheory.ConvolutionTheory.R2.Dat

theorem UpperTheory.ConvolutionTheory.R2.Dat.quadForm_act (h : GL (Fin 2) (A E)) (v : V4 F) : q4 D.δ (D.act h v) = (nu F h : (A F)ˣ) * q4 D.δ v := by sorry
