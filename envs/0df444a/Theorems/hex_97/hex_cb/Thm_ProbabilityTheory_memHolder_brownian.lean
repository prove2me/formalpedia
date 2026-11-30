-- Prove2me | Theorems.hex_97.hex_cb.Thm_ProbabilityTheory_memHolder_brownian
-- name    : ProbabilityTheory.memHolder_brownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:37:56.201507+00:00
-- url     : https://prove2.me/theorems/97cbdfdf-b3dc-4bbf-bdf9-fd0b2d8f92a3
-- title:
--   Local Hölder regularity of Brownian paths
-- statement:
--   For every path, time and exponent $\beta$ in $(0,1/2)$, canonical Brownian motion is Hölder continuous of order $\beta$ on some neighbourhood of that time.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L436-L438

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

theorem ProbabilityTheory.memHolder_brownian (ω : ℝ≥0 → ℝ) (t : ℝ≥0) (β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 2⁻¹) :
    ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (brownian · ω) U := by sorry
