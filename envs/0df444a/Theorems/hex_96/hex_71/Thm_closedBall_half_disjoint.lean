-- Prove2me | Theorems.hex_96.hex_71.Thm_closedBall_half_disjoint
-- name    : closedBall_half_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:24.277646+00:00
-- url     : https://prove2.me/theorems/9671f74d-b6ad-5b75-8bb5-f1a7ce205527
-- title:
--   closed Ball half disjoint: closed Ball half disjoint
-- statement:
--   If points x and y are ε-separated (dist x y > ε), then the closed balls of radius ε/2
--       around them are disjoint.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L315-L320
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L315-L320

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

theorem closedBall_half_disjoint {E : Type*} [PseudoMetricSpace E] {x y : E} {eps : ℝ}
    (_heps : 0 ≤ eps) (hsep : eps < dist x y) :
    Disjoint (Metric.closedBall x (eps / 2)) (Metric.closedBall y (eps / 2)) := by sorry
