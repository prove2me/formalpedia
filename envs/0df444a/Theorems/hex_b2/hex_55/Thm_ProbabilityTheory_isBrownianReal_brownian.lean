-- Prove2me | Theorems.hex_b2.hex_55.Thm_ProbabilityTheory_isBrownianReal_brownian
-- name    : ProbabilityTheory.isBrownianReal_brownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:36:15.062812+00:00
-- url     : https://prove2.me/theorems/b255925c-b9fd-51ce-85b7-2000474a7e78
-- title:
--   Construction of real Brownian motion
-- statement:
--   The process defined by the source construction on the Gaussian projective limit probability space is a real Brownian motion. In particular, the source predicate requires the pre-Brownian Gaussian increment structure and almost sure continuity of the paths. The theorem retains the exact canonical process and measure from the construction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L444-L445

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

theorem ProbabilityTheory.isBrownianReal_brownian : IsBrownianReal brownian gaussianLimit := by sorry
