-- Prove2me | Theorems.hex_5c.hex_a9.Thm_OAI_PiExponent_LiteralAnalytic_norm_actual_summand_le
-- name    : OAI.PiExponent.LiteralAnalytic.norm_actual_summand_le
-- status  : Open
-- author  : @Yuxuan Xu
-- created : 2026-10-11T21:55:56.992767+00:00
-- url     : https://prove2.me/theorems/5ca99c1a-4689-457d-96fa-9acaf545d88e
-- title:
--   Original norm actual summand le
-- statement:
--   For original fixed data $d$, $\nu\ge0$, $H>0$, a column selection and a choice family $f$, the norm of the literal summand $\bigl(\prod_r choiceScalar_d(r,f(r))\bigr)\det(choiceMatrix_d(selection,f))$ is at most the exponential with exactly the source collision, analytic-error and mean-row-weight exponent. All binders, finite domains and hypotheses are precisely the accompanying original formal statement.
-- source:
--   https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/PiExponent/Analysis/LiteralAnalyticSummand.lean#L201-L227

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

theorem OAI.PiExponent.LiteralAnalytic.norm_actual_summand_le {nu : ℝ} (d : FixedData nu) (hnu : 0 ≤ nu)
    {H : ℝ} (hH : 0 < H) (selection : Row d H → Column d H) (f : ChoiceFamily d H) :
    ‖(∏ r, choiceScalar d r (f r)) * (choiceMatrix d selection f).det‖ ≤
    Real.exp ((actualRowCount d H : ℝ) * H *
      (d.analyticError + Collision.collisionRemainder (actualRowCount d H) H +
        max (-collisionRate d H)
          (-nu * ((d.base.A : ℝ) * (1 - d.base.eta) - actualMean d H)))) := by
  sorry
