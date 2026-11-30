-- Prove2me | Theorems.hex_bb.hex_15.Thm_ProbabilityTheory_brownianCovMatrix_apply
-- name    : ProbabilityTheory.brownianCovMatrix_apply
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:25:07.647483+00:00
-- url     : https://prove2.me/theorems/bb151e75-b939-47c0-a0ad-dd67e0620000
-- title:
--   Probability Theory: brownian Cov Matrix apply
-- statement:
--   The source theorem `ProbabilityTheory.brownianCovMatrix_apply` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L47-L48

import Definitions.hex_10.hex_d9.Def_BrownianMotion_Gaussian_ProjectiveLimit_F000_BM8fd8dc52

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

theorem ProbabilityTheory.brownianCovMatrix_apply {I : Finset ℝ≥0} (s t : I) :
    brownianCovMatrix I s t = min s.1 t.1 := by sorry
