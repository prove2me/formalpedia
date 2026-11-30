-- Prove2me | Theorems.hex_6b.hex_17.Thm_condExp_inner_of_aestronglyMeasurable_right
-- name    : condExp_inner_of_aestronglyMeasurable_right
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:23:25.363771+00:00
-- url     : https://prove2.me/theorems/6b176a93-9bb6-4189-b6ff-20c7f1a03113
-- title:
--   cond Exp inner of aestrongly Measurable right
-- statement:
--   The source theorem `condExp_inner_of_aestronglyMeasurable_right` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeasureTheory.lean#L40-L43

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



variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {f g : Ω → E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

theorem condExp_inner_of_aestronglyMeasurable_right (hg : AEStronglyMeasurable[m] g P)
    (hfg : Integrable (fun ω ↦ ⟪f ω, g ω⟫) P) (hf : Integrable f P) :
    P[fun ω ↦ ⟪f ω, g ω⟫ | m] =ᵐ[P] (fun ω ↦ ⟪P[f | m] ω, g ω⟫) := by sorry
