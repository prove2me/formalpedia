-- Prove2me | Theorems.hex_72.hex_3d.Thm_ProbabilityTheory_IsPreBrownianReal_continuous_mk
-- name    : ProbabilityTheory.IsPreBrownianReal.continuous_mk
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:13:42.659934+00:00
-- url     : https://prove2.me/theorems/723d4183-963c-51e6-a9ef-da86dc02efc3
-- title:
--   Continuous paths of the canonical modification
-- statement:
--   Every path of the canonical modification of a real pre-Brownian process is continuous.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L139-L144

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

theorem ProbabilityTheory.IsPreBrownianReal.continuous_mk (h : IsPreBrownianReal X P) (ω : Ω) :
    Continuous (h.mk X · ω) := by sorry
