-- Prove2me | Theorems.hex_d1.hex_fb.Thm_MeasurableSpace_comap_process
-- name    : MeasurableSpace.comap_process
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:32:22.529497+00:00
-- url     : https://prove2.me/theorems/d1fb0a00-586d-4d43-b7b8-58e498bf6461
-- title:
--   Measurable Space: comap process
-- statement:
--   The source theorem `MeasurableSpace.comap_process` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeasureTheory.lean#L281-L286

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



namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y Z : Ω → ℝ} (c : ℝ)

end ProbabilityTheory

open ProbabilityTheory MeasurableSpace

theorem MeasurableSpace.comap_process {Ω T : Type*} {𝓧 : T → Type*} [∀ t, MeasurableSpace (𝓧 t)]
    (X : (t : T) → Ω → 𝓧 t) :
    MeasurableSpace.comap (fun ω t ↦ X t ω) MeasurableSpace.pi =
      ⨆ t, MeasurableSpace.comap (X t) inferInstance := by sorry
