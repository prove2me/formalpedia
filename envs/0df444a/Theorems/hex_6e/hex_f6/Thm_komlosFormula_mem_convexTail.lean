-- Prove2me | Theorems.hex_6e.hex_f6.Thm_komlosFormula_mem_convexTail
-- name    : komlosFormula_mem_convexTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:17.785386+00:00
-- url     : https://prove2.me/theorems/6ef6fd1c-1914-4eba-bd56-a7a0c8ecf6a0
-- title:
--   komlos Formula mem convex Tail
-- statement:
--   The source theorem `komlosFormula_mem_convexTail` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L236-L245

import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000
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

theorem komlosFormula_mem_convexTail (x : ℕ → ℕ → E) {cw : ℕ → ℕ → StdSimplex ℝ ℕ}
    (hcw : ∀ k n, ∀ m < n, (cw k n).weights m = 0) {i k : ℕ} (hik : i ≤ k) :
    komlosFormula x cw k i ∈ convexTail (komlosFormula x cw i i) := by sorry
