-- Prove2me | Theorems.hex_8d.hex_7f.Thm_halfBall_subset_enlargedBall
-- name    : halfBall_subset_enlargedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:46.927331+00:00
-- url     : https://prove2.me/theorems/8d7fc054-1b4a-5e97-97e7-a9f8920a66d7
-- title:
--   half Ball subset enlarged Ball: half Ball subset enlarged Ball
-- statement:
--   A half-radius ball around a point in closedBall(0, R) is contained in closedBall(0, R + eps/2).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L332-L343
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L332-L343

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
set_option autoImplicit false
open MeasureTheory Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem halfBall_subset_enlargedBall {E : Type*} [SeminormedAddCommGroup E]
    {x : E} {R eps : ℝ} (hx : x ∈ Metric.closedBall (0 : E) R) :
    Metric.closedBall x (eps / 2) ⊆ Metric.closedBall (0 : E) (R + eps / 2) := by sorry
