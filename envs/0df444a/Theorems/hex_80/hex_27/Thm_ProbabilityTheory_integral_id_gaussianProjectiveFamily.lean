-- Prove2me | Theorems.hex_80.hex_27.Thm_ProbabilityTheory_integral_id_gaussianProjectiveFamily
-- name    : ProbabilityTheory.integral_id_gaussianProjectiveFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:39:36.448051+00:00
-- url     : https://prove2.me/theorems/80272730-ad26-43dd-86e7-ae7ceb4209dc
-- title:
--   Probability Theory: integral id gaussian Projective Family
-- statement:
--   The source theorem `ProbabilityTheory.integral_id_gaussianProjectiveFamily` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L99-L104

import Definitions.hex_55.hex_9b.Def_BrownianMotion_Gaussian_ProjectiveLimit_F002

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

@[simp]
theorem ProbabilityTheory.integral_id_gaussianProjectiveFamily (I : Finset ℝ≥0) :
    ∫ x, x ∂(gaussianProjectiveFamily I) = 0 := by sorry
