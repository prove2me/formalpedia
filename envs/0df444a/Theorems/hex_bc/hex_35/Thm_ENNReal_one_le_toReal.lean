-- Prove2me | Theorems.hex_bc.hex_35.Thm_ENNReal_one_le_toReal
-- name    : ENNReal.one_le_toReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:17:03.73623+00:00
-- url     : https://prove2.me/theorems/bc35d349-722b-49f3-83a3-0e4c19aec8df
-- title:
--   ENNReal: one le to Real
-- statement:
--   The source theorem `ENNReal.one_le_toReal` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L29-L32

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

theorem ENNReal.one_le_toReal {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≠ ⊤) : 1 ≤ p.toReal := by sorry
