-- Prove2me | Theorems.hex_85.hex_30.Thm_ProbabilityTheory_covariance_brownian
-- name    : ProbabilityTheory.covariance_brownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:39:02.774131+00:00
-- url     : https://prove2.me/theorems/8530c3ab-e318-4eef-9899-b3de51a5f0c3
-- title:
--   Brownian covariance
-- statement:
--   For nonnegative times $s,t$, the covariance of canonical Brownian motion at these times is $\min(s,t)$.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L479-L480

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

theorem ProbabilityTheory.covariance_brownian (s t : ℝ≥0) : cov[brownian s, brownian t; gaussianLimit] = min s t := by sorry
