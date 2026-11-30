-- Prove2me | Theorems.hex_8a.hex_d6.Thm_coveringNumber_image_of_isometry
-- name    : coveringNumber_image_of_isometry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:23.538498+00:00
-- url     : https://prove2.me/theorems/8ad68ce4-bf4a-5b29-a419-d22b40d83ed2
-- title:
--   covering Number image of isometry: covering Number image of isometry
-- statement:
--   Covering number is preserved under isometric bijections
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L1411-L1448
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L1411-L1448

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
variable {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]

theorem coveringNumber_image_of_isometry {f : A → B} (hf : Isometry f) (hbij : Function.Bijective f)
    {eps : ℝ} (s : Set A) :
    coveringNumber eps (f '' s) = coveringNumber eps s := by sorry
