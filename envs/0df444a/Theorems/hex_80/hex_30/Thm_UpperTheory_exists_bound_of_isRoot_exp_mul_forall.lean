-- Prove2me | Theorems.hex_80.hex_30.Thm_UpperTheory_exists_bound_of_isRoot_exp_mul_forall
-- name    : UpperTheory.exists_bound_of_isRoot_exp_mul_forall
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:34:15.408499+00:00
-- url     : https://prove2.me/theorems/803011c5-3141-5ed0-b1b5-48d65a8660fc
-- title:
--   Upper Theory: exists bound of is Root exp mul forall
-- statement:
--   The Upper Theory construction uses the exists bound of is Root exp mul forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsBoundOfIsRootExpMulForall.lean#L6-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsBoundOfIsRootExpMulForall.lean#L6-L57

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_b4.hex_5a.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsBoundOfIsRootExpMulForall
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

theorem UpperTheory.exists_bound_of_isRoot_exp_mul_forall :
    ∀ (d : ℕ) (p : ℝ → ℂ[X]), (∀ t, p t ≠ 0 ∧ (p t).natDegree ≤ d) → ∃ M : ℝ, ∀ z : ℂ, (∀ t : ℝ, (p t).IsRoot (Complex.exp (z * t))) → ‖z‖ ≤ M := by sorry
