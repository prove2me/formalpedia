-- Prove2me | Theorems.hex_9c.hex_d0.Thm_UpperTheory_ConvolutionTheory_T4_pF_apply
-- name    : UpperTheory.ConvolutionTheory.T4.pF_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:29.461569+00:00
-- url     : https://prove2.me/theorems/9cd020cd-39a6-5336-890c-13081b4f2b69
-- title:
--   T4: p F apply
-- statement:
--   The T4 construction uses the p F apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/SelmerRankBoundLaurent.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/SelmerRankBoundLaurent.lean#L28-L28

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G
open scoped ENNReal NumberField.AdeleRing
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.T4
variable (K : Type) [Field K] [NumberField K] (n : ℕ)

theorem UpperTheory.ConvolutionTheory.T4.pF_apply (v : Pl K) (g : GA K n) : pF K n v g = finAt v g := by sorry
