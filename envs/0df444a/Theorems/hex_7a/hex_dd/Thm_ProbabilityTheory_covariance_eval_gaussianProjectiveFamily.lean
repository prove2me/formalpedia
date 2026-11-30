-- Prove2me | Theorems.hex_7a.hex_dd.Thm_ProbabilityTheory_covariance_eval_gaussianProjectiveFamily
-- name    : ProbabilityTheory.covariance_eval_gaussianProjectiveFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:27:40.121037+00:00
-- url     : https://prove2.me/theorems/7adde646-2751-41b5-ad71-88e32c7459b1
-- title:
--   Probability Theory: covariance eval gaussian Projective Family
-- statement:
--   The source theorem `ProbabilityTheory.covariance_eval_gaussianProjectiveFamily` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L109-L119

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

open scoped RealInnerProductSpace in
theorem ProbabilityTheory.covariance_eval_gaussianProjectiveFamily (I : Finset ℝ≥0) (s t : I) :
    cov[fun x ↦ x s, fun x ↦ x t; gaussianProjectiveFamily I] = min s.1 t.1 := by sorry
