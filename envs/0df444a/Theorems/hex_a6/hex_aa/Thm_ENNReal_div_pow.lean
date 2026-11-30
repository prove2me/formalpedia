-- Prove2me | Theorems.hex_a6.hex_aa.Thm_ENNReal_div_pow
-- name    : ENNReal.div_pow
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:17:02.212541+00:00
-- url     : https://prove2.me/theorems/a6aa358f-217f-5835-be9a-06ba21f38351
-- title:
--   ENNReal: div pow
-- statement:
--   The source theorem `ENNReal.div_pow` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L49-L50

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

protected theorem ENNReal.div_pow (a b : ℝ≥0∞) (n : ℕ) : (a / b) ^ n = a ^ n / b ^ n := by sorry
