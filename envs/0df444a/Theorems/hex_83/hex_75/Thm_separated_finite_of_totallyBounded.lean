-- Prove2me | Theorems.hex_83.hex_75.Thm_separated_finite_of_totallyBounded
-- name    : separated_finite_of_totallyBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:45.613521+00:00
-- url     : https://prove2.me/theorems/8375d404-173b-59dd-9c09-9c8bedd4d558
-- title:
--   separated finite of totally Bounded: separated finite of totally Bounded
-- statement:
--   Any ε-separated subset of a totally bounded set is finite.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L504-L544
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L504-L544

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

theorem separated_finite_of_totallyBounded {E : Type*} [PseudoMetricSpace E]
    {s : Set E} {eps : ℝ} (heps : 0 < eps) (hs : TotallyBounded s)
    {t : Set E} (ht_sub : t ⊆ s) (ht_sep : t.Pairwise (fun x y => eps < dist x y)) :
    t.Finite := by sorry
