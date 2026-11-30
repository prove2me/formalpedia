-- Prove2me | Theorems.hex_67.hex_4a.Thm_komlosFormula_succ
-- name    : komlosFormula_succ
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:15.825428+00:00
-- url     : https://prove2.me/theorems/674a185a-b000-4478-8cfd-ec565ac2f182
-- title:
--   komlos Formula succ
-- statement:
--   The source theorem `komlosFormula_succ` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L230-L234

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

theorem komlosFormula_succ (x : ℕ → ℕ → E) (cw : ℕ → ℕ → StdSimplex ℝ ℕ) (k i n : ℕ) :
    komlosFormula x cw (k + 1) i n =
      (cw (k + 1) n).weights.sum fun j c ↦ c • komlosFormula x cw k i j := by sorry
