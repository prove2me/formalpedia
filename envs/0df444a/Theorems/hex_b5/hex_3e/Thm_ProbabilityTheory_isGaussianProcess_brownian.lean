-- Prove2me | Theorems.hex_b5.hex_3e.Thm_ProbabilityTheory_isGaussianProcess_brownian
-- name    : ProbabilityTheory.isGaussianProcess_brownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:39:50.683965+00:00
-- url     : https://prove2.me/theorems/b53e963a-4969-4eec-8a73-167dfa9726b9
-- title:
--   Canonical Brownian motion is Gaussian
-- statement:
--   Canonical Brownian motion is a Gaussian process under the Gaussian projective limit measure.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L448-L449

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

theorem ProbabilityTheory.isGaussianProcess_brownian : IsGaussianProcess brownian gaussianLimit := by sorry
