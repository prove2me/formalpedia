-- Prove2me | Theorems.hex_51.hex_71.Thm_P2M_UpperTheory_ConvolutionTheory_R2_Dat___ne_zero_e0249080a67a
-- name    : P2M_UpperTheory_ConvolutionTheory_R2_Dat___ne_zero_e0249080a67a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:47:03.515484+00:00
-- url     : https://prove2.me/theorems/5171b4c5-9579-5929-9d12-4a0b2866f91d
-- title:
--   P2 M Upper Theory Convolution Theory R2 Dat   ne zero e0249080a67a: P2 M Upper Theory Convolution Theory R2 Dat   ne zero e0249080a67a
-- statement:
--   The P2 M Upper Theory Convolution Theory R2 Dat   ne zero e0249080a67a construction uses the P2 M Upper Theory Convolution Theory R2 Dat   ne zero e0249080a67a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/EqAmOfBarEq.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/EqAmOfBarEq.lean#L26-L26

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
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

theorem P2M_UpperTheory_ConvolutionTheory_R2_Dat___ne_zero_e0249080a67a : D.δ ≠ 0 := by sorry

alias «UpperTheory».«ConvolutionTheory».«R2».«Dat».«δ_ne_zero» := P2M_UpperTheory_ConvolutionTheory_R2_Dat___ne_zero_e0249080a67a
