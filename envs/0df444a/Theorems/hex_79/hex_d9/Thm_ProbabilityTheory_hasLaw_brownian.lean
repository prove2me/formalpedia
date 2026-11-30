-- Prove2me | Theorems.hex_79.hex_d9.Thm_ProbabilityTheory_hasLaw_brownian
-- name    : ProbabilityTheory.hasLaw_brownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:40:11.164762+00:00
-- url     : https://prove2.me/theorems/79d9ca24-4dca-495d-be31-3d1c9964b697
-- title:
--   Canonical Brownian path law
-- statement:
--   The full path map of canonical Brownian motion has the Gaussian projective limit law under the Gaussian projective limit measure.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L455-L457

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

theorem ProbabilityTheory.hasLaw_brownian : HasLaw (fun ω ↦ (brownian · ω)) gaussianLimit gaussianLimit := by sorry
