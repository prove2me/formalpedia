-- Prove2me | Theorems.hex_8c.hex_cb.Thm_ENNReal_ofReal_one_div
-- name    : ENNReal.ofReal_one_div
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:17:03.09165+00:00
-- url     : https://prove2.me/theorems/8ccb5a0b-58ee-4c83-a53b-62dd07dbe70c
-- title:
--   ENNReal: of Real one div
-- statement:
--   The source theorem `ENNReal.ofReal_one_div` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L14-L16

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

theorem ENNReal.ofReal_one_div {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal (1 / x) = 1 / (ENNReal.ofReal x) := by sorry
