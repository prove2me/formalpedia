-- Prove2me | Theorems.hex_73.hex_29.Thm_ENNReal_rpow_finsetSum_le_finsetSum_rpow
-- name    : ENNReal.rpow_finsetSum_le_finsetSum_rpow
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:18:56.171177+00:00
-- url     : https://prove2.me/theorems/732960fe-2ae6-48b2-bc8c-55933397b9d5
-- title:
--   ENNReal: rpow finset Sum le finset Sum rpow
-- statement:
--   The source theorem `ENNReal.rpow_finsetSum_le_finsetSum_rpow` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeanInequalities.lean#L46-L52

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities



open MeasureTheory ENNReal

open ENNReal

theorem ENNReal.rpow_finsetSum_le_finsetSum_rpow {p : ℝ} {ι : Type*} {I : Finset ι} {f : ι → ℝ≥0∞}
    (hp : 0 < p) (hp1 : p ≤ 1) : (∑ i ∈ I, f i) ^ p ≤ ∑ i ∈ I, f i ^ p := by sorry
