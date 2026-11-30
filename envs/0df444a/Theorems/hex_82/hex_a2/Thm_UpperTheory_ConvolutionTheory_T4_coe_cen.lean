-- Prove2me | Theorems.hex_82.hex_a2.Thm_UpperTheory_ConvolutionTheory_T4_coe_cen
-- name    : UpperTheory.ConvolutionTheory.T4.coe_cen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:22:37.407687+00:00
-- url     : https://prove2.me/theorems/82a2365f-06a1-5df9-b694-2871e79cf9d0
-- title:
--   T4: coe cen
-- statement:
--   The T4 construction uses the coe cen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/SplitEquiv.lean#L52-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/SplitEquiv.lean#L52-L52

import Definitions.hex_83.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotStage
import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology Filter UpperTheory.ConvolutionTheory.G
open scoped ENNReal Pointwise
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.T4
variable {V G Gi : Type} {Gv : V → Type} [Group G] [Group Gi] [∀ v, Group (Gv v)]

theorem UpperTheory.ConvolutionTheory.T4.coe_cen (f : G →* Gi) (g : G) (t : Subgroup.centralizer {g}) : (cen f g t : Gi) = f t := by sorry

attribute [defeq] UpperTheory.ConvolutionTheory.T4.coe_cen
