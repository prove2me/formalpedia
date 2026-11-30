-- Prove2me | Theorems.hex_59.hex_da.Thm_LeastSquares_l1LocalizedImage_coveringNumber_le
-- name    : LeastSquares.l1LocalizedImage_coveringNumber_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:20:21.759575+00:00
-- url     : https://prove2.me/theorems/59da2390-b193-57a6-8e74-89314a51a897
-- title:
--   Least Squares: l1 Localized Image covering Number le
-- statement:
--   Covering number bound for the localized ℓ₁ ball image
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L1099-L1106
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L1099-L1106

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1LocalizedImage_coveringNumber_le (x : Fin n → EuclideanSpace ℝ (Fin d))
    {R δ ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hcol : columnNormBound x) (hn : 0 < n) :
    coveringNumber ε (l1LocalizedImage x R δ) ≤ (2 * d + 1) ^ ⌈R ^ 2 / ε ^ 2⌉₊ := by sorry
