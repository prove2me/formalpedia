-- Prove2me | Theorems.hex_68.hex_70.Thm_OAI_PiExponent_LiteralAnalytic_actual_minor_expansion
-- name    : OAI.PiExponent.LiteralAnalytic.actual_minor_expansion
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-10-11T22:01:01.451698+00:00
-- url     : https://prove2.me/theorems/6870f62e-6800-4ef1-b44c-a173a6e3c66a
-- title:
--   Original actual minor expansion
-- statement:
--   The original selected-minor determinant equals the finite sum, over choice families $f$, of the original scalar product times the choice-matrix determinant. All binders, finite domains and hypotheses are precisely the accompanying original formal statement.
-- source:
--   https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/PiExponent/Analysis/AnalyticAggregate.lean#L12-L33

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Log
import Definitions.hex_04.hex_00.Def_OAI_NumberTheory_PiExponent_Analysis_AnalyticAggregate_RemainderData
import Definitions.hex_73.hex_74.Def_OAI_NumberTheory_PiExponent_Approximation_RowTranslation_CoreData
import Definitions.hex_20.hex_a3.Def_OAI_NumberTheory_PiExponent_Analysis_LiteralAnalyticSummand_InterfaceData

open scoped BigOperators Topology
open Filter
open OAI.PiExponent OAI.PiExponent.LiteralAnalytic OAI.PiExponent.DeterminantContradiction

theorem OAI.PiExponent.LiteralAnalytic.actual_minor_expansion {nu : ℝ} (d : FixedData nu) {H : ℝ}
    (selection : Row d H → Column d H) :
    (actualMinor d H selection).det =
      ∑ f : ChoiceFamily d H, (∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det := by
  sorry
