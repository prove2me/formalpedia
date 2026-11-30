-- Prove2me | Theorems.hex_a8.hex_68.Thm_ProbabilityTheory_hasLaw_brownian_eval
-- name    : ProbabilityTheory.hasLaw_brownian_eval
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:39:08.719572+00:00
-- url     : https://prove2.me/theorems/a868c6c3-3918-42c7-988e-e30fd6afe2ca
-- title:
--   Normal marginal distribution of Brownian motion
-- statement:
--   At every nonnegative time $t$, canonical Brownian motion has a centred normal distribution of variance $t$.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L459-L461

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

theorem ProbabilityTheory.hasLaw_brownian_eval {t : ℝ≥0} :
    HasLaw (brownian t) (gaussianReal 0 t) gaussianLimit := by sorry
