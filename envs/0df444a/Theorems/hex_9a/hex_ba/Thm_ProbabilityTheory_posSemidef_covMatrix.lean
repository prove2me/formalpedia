-- Prove2me | Theorems.hex_9a.hex_ba.Thm_ProbabilityTheory_posSemidef_covMatrix
-- name    : ProbabilityTheory.posSemidef_covMatrix
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:07:23.353072+00:00
-- url     : https://prove2.me/theorems/9aba9e31-82c1-4937-afbf-c2399df462e5
-- title:
--   Probability Theory: pos Semidef cov Matrix
-- statement:
--   The source theorem `ProbabilityTheory.posSemidef_covMatrix` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/CovMatrix.lean#L102-L104

import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covariance matrix

-/


open MeasureTheory InnerProductSpace NormedSpace WithLp
open scoped ENNReal NNReal Matrix

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

variable [FiniteDimensional ℝ E]

theorem ProbabilityTheory.posSemidef_covMatrix : (covMatrix μ).PosSemidef := by sorry
