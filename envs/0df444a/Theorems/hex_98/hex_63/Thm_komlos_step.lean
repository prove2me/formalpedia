-- Prove2me | Theorems.hex_98.hex_63.Thm_komlos_step
-- name    : komlos_step
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:12.230578+00:00
-- url     : https://prove2.me/theorems/9863cdae-84fc-55d4-a861-7075ec7d8b62
-- title:
--   komlos step
-- statement:
--   The source theorem `komlos_step` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L267-L297

import Definitions.hex_9c.hex_c0.Def_BrownianMotion_StochasticIntegral_Komlos_F001

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

theorem komlos_step {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M) (k : ℕ)
  (cw : ℕ → ℕ → StdSimplex ℝ ℕ) :
  ∃ (cw_new : ℕ → ℕ → StdSimplex ℝ ℕ),
    (∃ glim : E, Tendsto (komlosFormula x cw_new (k+1) (k+1)) atTop (𝓝 glim))
    ∧ (∀ i ≤ k, cw_new i = cw i) ∧ (∀ n, ∀ m < n, (cw_new (k+1) n).weights m = 0) := by sorry
