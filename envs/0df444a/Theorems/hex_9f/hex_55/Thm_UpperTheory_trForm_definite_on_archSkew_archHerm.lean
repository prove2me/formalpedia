-- Prove2me | Theorems.hex_9f.hex_55.Thm_UpperTheory_trForm_definite_on_archSkew_archHerm
-- name    : UpperTheory.trForm_definite_on_archSkew_archHerm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:42:40.570277+00:00
-- url     : https://prove2.me/theorems/9f553c95-45fb-56f2-a8a5-876c559c2c66
-- title:
--   Upper Theory: tr Form definite on arch Skew arch Herm
-- statement:
--   The Upper Theory construction uses the tr Form definite on arch Skew arch Herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TrFormDefiniteOnArchSkewArchHerm.lean#L50-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TrFormDefiniteOnArchSkewArchHerm.lean#L50-L76

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_62.hex_4a.Def_Development_AutomorphicArithmetic_TwistedTraces_TraceMixedSpaceEqMixedTraceLMul
import Definitions.hex_e1.hex_3b.Def_Development_AutomorphicArithmetic_TwistedTraces_TrFormDefiniteOnArchSkewArchHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C Polynomial Topology

theorem UpperTheory.trForm_definite_on_archSkew_archHerm :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), (∀ X ∈ archSkew K n, X ≠ 0 → trForm K n X X < 0) ∧ (∀ X ∈ archHerm K n, X ≠ 0 → 0 < trForm K n X X) ∧ (∀ X ∈ archSkew K n, ∀ Y ∈ archHerm K n, trForm K n X Y = 0) := by sorry
