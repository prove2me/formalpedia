-- Prove2me | Theorems.hex_51.hex_12.Thm_volume_closedBall_euclidean
-- name    : volume_closedBall_euclidean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:56.720359+00:00
-- url     : https://prove2.me/theorems/511223b1-e52f-52f4-9de8-313b05a7c71c
-- title:
--   volume closed Ball euclidean: volume closed Ball euclidean
-- statement:
--   The volume of a closed ball in EuclideanSpace is proportional to r^d.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L370-L375
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L370-L375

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

theorem volume_closedBall_euclidean (x : EuclideanSpace ℝ ι) (r : ℝ) :
    MeasureTheory.volume (Metric.closedBall x r) =
    ENNReal.ofReal r ^ (Fintype.card ι) *
      ENNReal.ofReal (Real.pi.sqrt ^ Fintype.card ι /
        Real.Gamma (Fintype.card ι / 2 + 1)) := by sorry
