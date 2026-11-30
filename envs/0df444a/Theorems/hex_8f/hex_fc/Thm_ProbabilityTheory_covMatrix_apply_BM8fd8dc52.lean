-- Prove2me | Theorems.hex_8f.hex_fc.Thm_ProbabilityTheory_covMatrix_apply_BM8fd8dc52
-- name    : ProbabilityTheory.covMatrix_apply_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:27:11.325969+00:00
-- url     : https://prove2.me/theorems/8ffc1b58-97ac-44b8-ab4d-8f7ab46f5c2b
-- title:
--   Probability Theory: cov Matrix apply
-- statement:
--   The source theorem `ProbabilityTheory.covMatrix_apply` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/CovMatrix.lean#L68-L71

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

theorem ProbabilityTheory.covMatrix_apply_BM8fd8dc52 (μ : Measure E) (i j : Fin (Module.finrank ℝ E)) :
    covMatrix μ i j =
      covarianceBilin μ (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j) := by sorry
