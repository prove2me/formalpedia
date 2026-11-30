-- Prove2me | Theorems.hex_89.hex_22.Thm_komlos_convex_weights
-- name    : komlos_convex_weights
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:19.210163+00:00
-- url     : https://prove2.me/theorems/8922472f-d3a4-55a9-90b1-8f30af0983fc
-- title:
--   komlos convex weights
-- statement:
--   The source theorem `komlos_convex_weights` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L345-L355

import Definitions.hex_5b.hex_c8.Def_BrownianMotion_StochasticIntegral_Komlos_F002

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

theorem komlos_convex_weights {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M) :
    ∃ (cw : ℕ → ℕ → StdSimplex ℝ ℕ),
    (∀ k : ℕ, ∃ glim : E, Tendsto (komlosFormula x cw k k) atTop (𝓝 glim))
    ∧ (∀ k n, ∀ m < n, (cw k n).weights m = 0) := by sorry
