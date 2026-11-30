-- Prove2me | Theorems.hex_88.hex_1d.Thm_ProbabilityTheory_isProjectiveLimit_gaussianLimit
-- name    : ProbabilityTheory.isProjectiveLimit_gaussianLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:39:55.345361+00:00
-- url     : https://prove2.me/theorems/881d7b20-872c-4d65-b17d-6eea77210106
-- title:
--   Probability Theory: is Projective Limit gaussian Limit
-- statement:
--   The source theorem `ProbabilityTheory.isProjectiveLimit_gaussianLimit` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L188-L190

import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pre-Brownian motion as a projective limit

-/


open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

namespace L2

variable {ι : Type*} [Finite ι]
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/- In an `L2` space, the matrix of intersections of pairs of sets is positive semi-definite. -/

end L2

open ProbabilityTheory

variable {ι : Type*} {d : ℕ}

variable [DecidableEq ι]

theorem ProbabilityTheory.isProjectiveLimit_gaussianLimit :
    IsProjectiveLimit gaussianLimit gaussianProjectiveFamily := by sorry
