-- Prove2me | Theorems.hex_5a.hex_59.Thm_komlos_uniform_convergence
-- name    : komlos_uniform_convergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:15.605793+00:00
-- url     : https://prove2.me/theorems/5a5950e1-61cb-5820-8b93-6078f3c12a20
-- title:
--   komlos uniform convergence
-- statement:
--   The source theorem `komlos_uniform_convergence` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L390-L402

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

omit [CompleteSpace E] in

theorem komlos_uniform_convergence (x : ℕ → ℕ → E) {cw : ℕ → ℕ → StdSimplex ℝ ℕ}
    (hcw : ∀ k n, ∀ m < n, (cw k n).weights m = 0) {i : ℕ} {lim : E}
    (hlim : Tendsto (komlosFormula x cw i i) atTop (𝓝 lim)) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ i, dist (komlosFormula x cw k i n) lim < ε := by sorry
