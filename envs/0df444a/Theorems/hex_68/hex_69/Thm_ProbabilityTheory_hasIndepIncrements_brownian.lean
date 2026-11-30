-- Prove2me | Theorems.hex_68.hex_69.Thm_ProbabilityTheory_hasIndepIncrements_brownian
-- name    : ProbabilityTheory.hasIndepIncrements_brownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:41:09.713059+00:00
-- url     : https://prove2.me/theorems/686992a9-9b0c-43bb-a1fe-f6c02b579c3f
-- title:
--   Independent increments of canonical Brownian motion
-- statement:
--   Canonical Brownian motion has independent increments under the Gaussian projective limit measure.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L482-L483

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

-- for blueprint

theorem ProbabilityTheory.hasIndepIncrements_brownian : HasIndepIncrements brownian gaussianLimit := by sorry
