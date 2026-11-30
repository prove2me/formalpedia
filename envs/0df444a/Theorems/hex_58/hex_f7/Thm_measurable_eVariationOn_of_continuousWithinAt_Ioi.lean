-- Prove2me | Theorems.hex_58.hex_f7.Thm_measurable_eVariationOn_of_continuousWithinAt_Ioi
-- name    : measurable_eVariationOn_of_continuousWithinAt_Ioi
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:41:12.071308+00:00
-- url     : https://prove2.me/theorems/58f77d82-ba95-436d-b8be-e898b6527fa3
-- title:
--   measurable e Variation On of continuous Within At Ioi
-- statement:
--   The source theorem `measurable_eVariationOn_of_continuousWithinAt_Ioi` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/VariationProcess.lean#L125-L140

import Definitions.hex_7c.hex_f5.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F000
import Definitions.hex_61.hex_b0.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F001
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Process.Adapted
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-!
# The variation process

## Main definitions

* `variationProcess`: the pathwise variation of `X` from a starting time `a`, as a process.

## Main results

* `measurable_eVariationOn_of_countable`: the variation of a family of functions over a countable
  set of points is measurable in the parameter.
* `measurable_eVariationOn_of_continuousWithinAt`, `..._of_continuousWithinAt_Ioi` and
  `..._of_continuousWithinAt_Iio`: the variation of a family of functions over a set `s` is
  measurable in the parameter, assuming continuous, right-continuous and left-continuous functions
  respectively. The first result assumes separability of the domain, the other two require it to be
  second countable.
* `variationProcess_nonneg`: for `a ≤ t` the variation process is nonnegative.
* `monotone_variationProcess`: the variation process of a path of locally bounded variation is
  monotone in time.
* `MeasureTheory.StronglyAdapted.measurable_variationProcess_of_continuous`,
  `..._of_continuousWithinAt_Ioi` and `..._of_continuousWithinAt_Iio`: for `a ≤ t`, the value at
  time `t` of the variation process of a strongly adapted process is `𝓕 t`-measurable, assuming
  continuous, right-continuous and left-continuous paths respectively.

-/


open MeasureTheory Set TopologicalSpace
open scoped Topology

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

variable [LinearOrder ι] [PseudoEMetricSpace E]



variable [TopologicalSpace ι]

section Separable

end Separable

theorem measurable_eVariationOn_of_continuousWithinAt_Ioi [OrderTopology ι]
    [SecondCountableTopology ι] {s : Set ι} {X : ι → Ω → E}
    (hX : ∀ i ∈ s, StronglyMeasurable[mΩ] (X i))
    (hcont : ∀ ω, ∀ i ∈ s, ContinuousWithinAt (X · ω) (s ∩ Ioi i) i) :
    Measurable[mΩ] fun ω ↦ eVariationOn (X · ω) s := by sorry
