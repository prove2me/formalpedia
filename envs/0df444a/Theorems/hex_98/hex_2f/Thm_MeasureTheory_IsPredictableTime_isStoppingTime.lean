-- Prove2me | Theorems.hex_98.hex_2f.Thm_MeasureTheory_IsPredictableTime_isStoppingTime
-- name    : MeasureTheory.IsPredictableTime.isStoppingTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:43:32.441233+00:00
-- url     : https://prove2.me/theorems/982f61c7-2760-4a79-aa7e-fe8624068e5f
-- title:
--   Measure Theory Is Predictable Time: is Stopping Time
-- statement:
--   A predictable time is a stopping time.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/PredictableTime.lean#L43-L58

import Definitions.hex_0f.hex_5a.Def_BrownianMotion_StochasticIntegral_PredictableTime_F000

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/


open ProbabilityTheory ENNReal Filter
open scoped Topology

open MeasureTheory

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]
  {τ σ : Ω → WithTop ι} {A : Set Ω}



variable [Preorder ι] {𝓕 : Filtration ι mΩ}

variable [OrderBot ι]

theorem MeasureTheory.IsPredictableTime.isStoppingTime (hτ : IsPredictableTime 𝓕 τ) :
    IsStoppingTime 𝓕 τ := by sorry
