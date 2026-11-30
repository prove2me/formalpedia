-- Prove2me | Theorems.hex_d9.hex_d9.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiWeightedSquareSeries
-- name    : QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedSquareSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T21:52:12.845196+00:00
-- url     : https://prove2.me/theorems/d9d9c4a2-96df-4a27-b810-3d2c0ceffb47
-- title:
--   Tanner Lifted Product: coeff jacobi Weighted Square Series
-- statement:
--   The Tanner Lifted Product construction uses the coeff jacobi Weighted Square Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiThetaSeries.lean#L98-L101
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiThetaSeries.lean#L98-L101

import Definitions.hex_7f.hex_ac.Def_QEC_Coding_ExpanderCodes_JacobiThetaProduct
import Definitions.hex_03.hex_9e.Def_QEC_Coding_ExpanderCodes_JacobiThetaSeries
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Finset PowerSeries

theorem QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedSquareSeries (n : ℕ) :
    PowerSeries.coeff n jacobiWeightedSquareSeries =
      ∑ z ∈ integerSquareRoots n, (2 * (z : ℚ)) ^ 2 := by sorry
