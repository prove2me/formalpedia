-- Prove2me | Theorems.hex_ce.hex_b2.Thm_ProbabilityTheory_hasStronglyMeasurableSupProcess_const
-- name    : ProbabilityTheory.hasStronglyMeasurableSupProcess_const
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:35:02.04965+00:00
-- url     : https://prove2.me/theorems/ceb2ae89-7cc2-44d2-970d-e14f77a80fb3
-- title:
--   Strong measurability of the constant-process supremum
-- statement:
--   The supremum process associated with a deterministic constant is strongly measurable under the source assumptions. The original statement has an independently checked local proof.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L92-L95

import Definitions.hex_fc.hex_e2.Def_BrownianMotion_StochasticIntegral_ClassD_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Locally integrable, class D, class DL

-/


open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

end MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}

theorem ProbabilityTheory.hasStronglyMeasurableSupProcess_const [LinearOrder ι] [MeasurableSpace ι] (c : E) :
    HasStronglyMeasurableSupProcess (fun _ _ ↦ c : ι → Ω → E) (mΩ := mΩ) := by sorry
