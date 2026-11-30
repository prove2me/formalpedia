-- Prove2me | Theorems.hex_c9.hex_02.Thm_ProbabilityTheory_measurable_brownian
-- name    : ProbabilityTheory.measurable_brownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:40:52.311411+00:00
-- url     : https://prove2.me/theorems/c9024567-a3b5-417e-8b3d-3a8f623231b5
-- title:
--   Measurable coordinates of canonical Brownian motion
-- statement:
--   Every fixed-time coordinate of canonical Brownian motion is measurable.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L428-L430

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/


open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

open ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

-- for blueprint

@[fun_prop]
theorem ProbabilityTheory.measurable_brownian (t : ℝ≥0) : Measurable (brownian t) := by sorry
