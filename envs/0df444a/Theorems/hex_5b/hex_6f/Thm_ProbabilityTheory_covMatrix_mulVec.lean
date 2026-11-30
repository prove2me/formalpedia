-- Prove2me | Theorems.hex_5b.hex_6f.Thm_ProbabilityTheory_covMatrix_mulVec
-- name    : ProbabilityTheory.covMatrix_mulVec
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:27:09.712302+00:00
-- url     : https://prove2.me/theorems/5b6ff251-2e76-442e-9ac6-aeb2818691c4
-- title:
--   Probability Theory: cov Matrix mul Vec
-- statement:
--   The source theorem `ProbabilityTheory.covMatrix_mulVec` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/CovMatrix.lean#L73-L77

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

theorem ProbabilityTheory.covMatrix_mulVec (x : Fin (Module.finrank ℝ E) → ℝ) :
    (covMatrix μ).mulVec x = fun i ↦
      covarianceBilin μ (stdOrthonormalBasis ℝ E i) (∑ j, x j • stdOrthonormalBasis ℝ E j) := by sorry
