-- Prove2me | Theorems.hex_6e.hex_37.Thm_ENNReal_rpow_iSup
-- name    : ENNReal.rpow_iSup
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:18:56.321481+00:00
-- url     : https://prove2.me/theorems/6e37e8cf-2362-422a-937b-a3806b60200a
-- title:
--   ENNReal: rpow i Sup
-- statement:
--   The source theorem `ENNReal.rpow_iSup` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L37-L47

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

theorem ENNReal.rpow_iSup {ι : Type*} (f : ι → ℝ≥0∞) {x : ℝ} (hx : 0 < x) :
    (⨆ i, f i) ^ x = ⨆ i, (f i) ^ x := by sorry
