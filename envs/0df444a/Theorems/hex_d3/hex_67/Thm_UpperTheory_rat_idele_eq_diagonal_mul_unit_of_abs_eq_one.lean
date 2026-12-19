-- Prove2me | Theorems.hex_d3.hex_67.Thm_UpperTheory_rat_idele_eq_diagonal_mul_unit_of_abs_eq_one
-- name    : UpperTheory.rat_idele_eq_diagonal_mul_unit_of_abs_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:02:10.217212+00:00
-- url     : https://prove2.me/theorems/d367402c-7ee2-56f9-a51b-8f7c7d217c56
-- title:
--   Upper Theory: rat idele eq diagonal mul unit of abs eq one
-- statement:
--   The Upper Theory construction uses the rat idele eq diagonal mul unit of abs eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/RatIdeleEqDiagonalMulUnitOfAbsEqOne.lean#L27-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/RatIdeleEqDiagonalMulUnitOfAbsEqOne.lean#L27-L47

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_2e.hex_12.Def_Development_AutomorphicArithmetic_WhittakerHecke_RatIdeleEqDiagonalMulUnitOfAbsEqOne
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical

theorem UpperTheory.rat_idele_eq_diagonal_mul_unit_of_abs_eq_one :
    ∀ a : IdeleGroup ℚ, ab a = 1 → ∃ (r : ℚˣ), ∃ u ∈ UU, a = IdeleGroup.diagonal ℚ r * u := by sorry
