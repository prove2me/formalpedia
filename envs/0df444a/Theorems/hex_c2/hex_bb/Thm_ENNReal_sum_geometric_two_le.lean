-- Prove2me | Theorems.hex_c2.hex_bb.Thm_ENNReal_sum_geometric_two_le
-- name    : ENNReal.sum_geometric_two_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:18:56.771901+00:00
-- url     : https://prove2.me/theorems/c2bb89da-9098-4b55-9139-633e6d43cabe
-- title:
--   ENNReal: sum geometric two le
-- statement:
--   The source theorem `ENNReal.sum_geometric_two_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L11-L12

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

protected theorem ENNReal.sum_geometric_two_le (n : ℕ) : ∑ i ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ i ≤ 2 := by sorry
