-- Prove2me | Theorems.hex_98.hex_7f.Thm_ProbabilityTheory_measurePreserving_equiv_multivariateGaussian
-- name    : ProbabilityTheory.measurePreserving_equiv_multivariateGaussian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:59:13.878568+00:00
-- url     : https://prove2.me/theorems/987f2746-cd13-5985-a840-a0f0ecd96573
-- title:
--   Probability Theory: measure Preserving equiv multivariate Gaussian
-- statement:
--   The source theorem `ProbabilityTheory.measurePreserving_equiv_multivariateGaussian` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L70-L74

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

theorem ProbabilityTheory.measurePreserving_equiv_multivariateGaussian (I : Finset ℝ≥0) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (I → ℝ)).symm
      (multivariateGaussian 0 (brownianCovMatrix I)) (gaussianProjectiveFamily I) := by sorry
