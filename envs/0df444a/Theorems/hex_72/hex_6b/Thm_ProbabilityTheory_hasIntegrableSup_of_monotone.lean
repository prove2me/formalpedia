-- Prove2me | Theorems.hex_72.hex_6b.Thm_ProbabilityTheory_hasIntegrableSup_of_monotone
-- name    : ProbabilityTheory.hasIntegrableSup_of_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:30:40.578095+00:00
-- url     : https://prove2.me/theorems/726bc042-9e13-56d1-b3f7-ebfac4a8894f
-- title:
--   Integrability of the supremum of a monotone process
-- statement:
--   A jointly strongly measurable, nonnegative process with monotone paths and integrable coordinates has integrable running supremum. The original statement has an independently checked local proof.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L112-L124

import Definitions.hex_18.hex_5a.Def_BrownianMotion_StochasticIntegral_ClassD_F001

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

theorem ProbabilityTheory.hasIntegrableSup_of_monotone [LinearOrder ι] [MeasurableSpace ι] {X : ι → Ω → ℝ}
    (hX_meas : StronglyMeasurable (Function.uncurry X)) (hX_mono : ∀ ω, Monotone (X · ω))
    (hX_nonneg : 0 ≤ X) (hX_int : ∀ t, Integrable (X t) P) :
    HasIntegrableSup X P := by sorry
