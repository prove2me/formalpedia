-- Prove2me | Theorems.hex_70.hex_71.Thm_ProbabilityTheory_IsPreBrownianReal_isBrownianReal_mk
-- name    : ProbabilityTheory.IsPreBrownianReal.isBrownianReal_mk
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:17:16.626648+00:00
-- url     : https://prove2.me/theorems/70714a81-6e46-4a66-984e-1cbd3cc77d17
-- title:
--   The canonical modification is Brownian motion
-- statement:
--   The canonical continuous modification of any real pre-Brownian process is real Brownian motion under the original measure.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L197-L200

import Definitions.hex_13.hex_83.Def_BrownianMotion_Gaussian_BrownianMotion_F000_BM8fd8dc52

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


variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

theorem ProbabilityTheory.IsPreBrownianReal.isBrownianReal_mk (h : IsPreBrownianReal X P) :
    IsBrownianReal (h.mk X) P := by sorry
