-- Prove2me | Theorems.hex_5d.hex_0a.Thm_ProbabilityTheory_integral_id_gaussianProjectiveFamily_u0027__p2m_d4be6380362c
-- name    : ProbabilityTheory.integral_id_gaussianProjectiveFamily_u0027__p2m_d4be6380362c
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:38:49.354091+00:00
-- url     : https://prove2.me/theorems/5d0a42fb-1c9a-5104-ba10-45f2e00fef31
-- title:
--   Probability Theory: integral id gaussian Projective Family
-- statement:
--   The source theorem `ProbabilityTheory.integral_id_gaussianProjectiveFamily'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L106-L107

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

theorem ProbabilityTheory.integral_id_gaussianProjectiveFamily_u0027__p2m_d4be6380362c (I : Finset ℝ≥0) :
    ∫ x, id x ∂(gaussianProjectiveFamily I) = 0 := by sorry
