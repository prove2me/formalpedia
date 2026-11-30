-- Prove2me | Theorems.hex_61.hex_e4.Thm_ProbabilityTheory_maximal_ineq_u0027__p2m_31e16f99e2e3
-- name    : ProbabilityTheory.maximal_ineq_u0027__p2m_31e16f99e2e3
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:55:39.503268+00:00
-- url     : https://prove2.me/theorems/61e4635a-d149-4b4b-8878-36bfebb7a177
-- title:
--   Probability Theory: maximal ineq
-- statement:
--   The source theorem `ProbabilityTheory.maximal_ineq'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobLp.lean#L33-L43

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Adapted

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

/-! # Doob's Lᵖ inequality

-/


open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]



-- TODO: Mathlib version uses `ε • (P ...) ≤ ENNReal.ofReal (∫ ω in ..., ... ∂P)`
-- which should be changed to `ε • (P.real ...) ≤ ∫ ω in ..., ... ∂P`,
-- using the more recent `Measure.real` API as follows:

theorem ProbabilityTheory.maximal_ineq_u0027__p2m_31e16f99e2e3 {𝓕 : Filtration ℕ mΩ} {f : ℕ → Ω → ℝ} (hsub : Submartingale f 𝓕 P)
    (hnonneg : 0 ≤ f) (ε : ℝ≥0) (n : ℕ) :
    ε • P.real {ω | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => f k ω} ≤
    ∫ ω in {ω | (ε : ℝ) ≤ (range (n + 1)).sup' nonempty_range_add_one fun k => f k ω},
      f n ω ∂P := by sorry
