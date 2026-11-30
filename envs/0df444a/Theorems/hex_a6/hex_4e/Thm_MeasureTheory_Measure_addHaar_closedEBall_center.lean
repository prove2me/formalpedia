-- Prove2me | Theorems.hex_a6.hex_4e.Thm_MeasureTheory_Measure_addHaar_closedEBall_center
-- name    : MeasureTheory.Measure.addHaar_closedEBall_center
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:45:06.122201+00:00
-- url     : https://prove2.me/theorems/a64e2667-4bc0-4d55-a8f3-e4f058bbf292
-- title:
--   Measure Theory Measure: add Haar closed EBall center
-- statement:
--   The source theorem `MeasureTheory.Measure.addHaar_closedEBall_center` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeasureTheory.lean#L218-L226

import Definitions.hex_20.hex_9c.Def_BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Topology.MetricSpace.MetricSeparated


/-!
# Measure theory lemmas to be upstreamed to Mathlib
-/


open MeasureTheory WithLp

open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

section CondExp

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {f g : Ω → E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

end CondExp

attribute [fun_prop] aemeasurable_id'

namespace ProbabilityTheory

section covariance

end covariance

end ProbabilityTheory

--generalizing `MeasureTheory.Measure.addHaar_ball_center`

open Metric

theorem MeasureTheory.Measure.addHaar_closedEBall_center {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddLeftInvariant] (x : E)
    (r : ℝ≥0∞) :
    μ (closedEBall x r) = μ (closedEBall (0 : E) r) := by sorry
