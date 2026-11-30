-- Prove2me | Theorems.hex_79.hex_1c.Thm_ProbabilityTheory_IsPreBrownianReal_mk_ae_eq
-- name    : ProbabilityTheory.IsPreBrownianReal.mk_ae_eq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:18:55.959614+00:00
-- url     : https://prove2.me/theorems/791c51f7-f83b-4a17-b656-f961e681e594
-- title:
--   Almost sure coordinate equality for the modification
-- statement:
--   The canonical modification equals the original pre-Brownian process almost surely at each fixed time.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L135-L137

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


variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

theorem ProbabilityTheory.IsPreBrownianReal.mk_ae_eq (h : IsPreBrownianReal X P) (t : ℝ≥0) :
    h.mk X t =ᵐ[P] X t := by sorry
