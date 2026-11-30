-- Prove2me | Theorems.hex_91.hex_c2.Thm_ProbabilityTheory_variance_eval_gaussianProjectiveFamily
-- name    : ProbabilityTheory.variance_eval_gaussianProjectiveFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:12:50.751387+00:00
-- url     : https://prove2.me/theorems/91c25a3a-4508-582d-91e1-d8d184c7f33f
-- title:
--   Probability Theory: variance eval gaussian Projective Family
-- statement:
--   The source theorem `ProbabilityTheory.variance_eval_gaussianProjectiveFamily` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L121-L124

import Definitions.hex_b9.hex_4d.Def_BrownianMotion_Gaussian_ProjectiveLimit_F001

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

theorem ProbabilityTheory.variance_eval_gaussianProjectiveFamily {I : Finset ℝ≥0} (s : I) :
    Var[fun x ↦ x s; gaussianProjectiveFamily I] = s := by sorry
