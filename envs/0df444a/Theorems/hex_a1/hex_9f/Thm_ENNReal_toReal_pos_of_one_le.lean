-- Prove2me | Theorems.hex_a1.hex_9f.Thm_ENNReal_toReal_pos_of_one_le
-- name    : ENNReal.toReal_pos_of_one_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:18:58.004939+00:00
-- url     : https://prove2.me/theorems/a19f6803-e22d-4b80-a9a3-1f6e36c6f356
-- title:
--   ENNReal: to Real pos of one le
-- statement:
--   The source theorem `ENNReal.toReal_pos_of_one_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L34-L35

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

theorem ENNReal.toReal_pos_of_one_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≠ ⊤) : 0 < p.toReal := by sorry
