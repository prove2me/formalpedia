-- Prove2me | Theorems.hex_d9.hex_fd.Thm_ProbabilityTheory_IsPreBrownianReal_isFilteredPreBrownian
-- name    : ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:19:04.65855+00:00
-- url     : https://prove2.me/theorems/d9fdcd2a-b072-4bf5-a30f-8b10d37bd10b
-- title:
--   Probability Theory Is Pre Brownian Real: is Filtered Pre Brownian
-- statement:
--   The source theorem `ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownian` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L153-L167

import Definitions.hex_19.hex_87.Def_BrownianMotion_Gaussian_BrownianMotion_F001_BM8fd8dc52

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

theorem ProbabilityTheory.IsPreBrownianReal.isFilteredPreBrownian (h : IsPreBrownianReal X P)
    (hX : ∀ t : ℝ≥0, Measurable (X t)) :
    IsFilteredPreBrownian X (natural X (fun t ↦ (hX t).stronglyMeasurable)) P := by sorry
