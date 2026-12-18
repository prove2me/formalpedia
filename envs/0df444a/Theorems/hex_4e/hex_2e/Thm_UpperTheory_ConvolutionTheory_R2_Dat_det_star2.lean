-- Prove2me | Theorems.hex_4e.hex_2e.Thm_UpperTheory_ConvolutionTheory_R2_Dat_det_star2
-- name    : UpperTheory.ConvolutionTheory.R2.Dat.det_star2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:24:42.706892+00:00
-- url     : https://prove2.me/theorems/4e2e4207-8d41-57b9-8841-2abfe239a06a
-- title:
--   Dat: det star2
-- statement:
--   The Dat construction uses the det star2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousQuaternaryQuadraticForm.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/ContinuousQuaternaryQuadraticForm.lean#L38-L39

import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
import Definitions.hex_31.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousQuaternaryQuadraticForm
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

theorem UpperTheory.ConvolutionTheory.R2.Dat.det_star2 (X : Matrix (Fin 2) (Fin 2) (A E)) : (D.star2 X).det = D.bar X.det := by sorry
