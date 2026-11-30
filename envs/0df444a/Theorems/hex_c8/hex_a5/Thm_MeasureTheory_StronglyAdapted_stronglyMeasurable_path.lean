-- Prove2me | Theorems.hex_c8.hex_a5.Thm_MeasureTheory_StronglyAdapted_stronglyMeasurable_path
-- name    : MeasureTheory.StronglyAdapted.stronglyMeasurable_path
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:50:58.302642+00:00
-- url     : https://prove2.me/theorems/c8a5d642-170e-5d90-a7bc-8a21d36d0c66
-- title:
--   Measure Theory Strongly Adapted: strongly Measurable path
-- statement:
--   A strongly adapted process with right-continuous paths is strongly measurable as a path-valued
--   random variable `Ω → (ι → E)`.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StronglyMeasurablePath.lean#L209-L214

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Adapted

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Strong measurability of the path map of a right-continuous process

A process `X : ι → Ω → E` can be seen as a path-valued random variable `Ω → (ι → E)`, where
`ι → E` carries the product topology. We show that if each `X i` is strongly measurable and
every path `X · ω` is right-continuous, then that path map is strongly measurable.

## Main results

* `stronglyMeasurable_path_of_isRightContinuous`: the path map of a right-continuous process
  with strongly measurable marginals is strongly measurable.
* `MeasureTheory.StronglyAdapted.stronglyMeasurable_path`: the same statement for a strongly
  adapted process with right-continuous paths.

-/


open Filter Function Set TopologicalSpace
open scoped Topology

open MeasureTheory

section PathApprox

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  [MeasurableSpace E] [PseudoEMetricSpace E] [OpensMeasurableSpace E] [AddCommMonoid E]
  {X : ι → Ω → E} {e : ℕ → E} {s : Finset ι} {n : ℕ}

end PathApprox



variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] {X : ι → Ω → E}

theorem MeasureTheory.StronglyAdapted.stronglyMeasurable_path {𝓕 : Filtration ι mΩ}
    (hX : StronglyAdapted 𝓕 X) (hX_cont : ∀ ω, IsRightContinuous (X · ω)) :
    StronglyMeasurable (fun ω ↦ (X · ω)) := by sorry
