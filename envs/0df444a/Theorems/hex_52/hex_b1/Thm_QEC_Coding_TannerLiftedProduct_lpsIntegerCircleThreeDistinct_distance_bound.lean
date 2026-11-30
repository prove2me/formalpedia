-- Prove2me | Theorems.hex_52.hex_b1.Thm_QEC_Coding_TannerLiftedProduct_lpsIntegerCircleThreeDistinct_distance_bound
-- name    : QEC.Coding.TannerLiftedProduct.lpsIntegerCircleThreeDistinct_distance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T21:49:30.960859+00:00
-- url     : https://prove2.me/theorems/52b1df59-b72c-4588-9ae8-10e87d309ffe
-- title:
--   Tanner Lifted Product: lps Integer Circle Three Distinct distance bound
-- statement:
--   The Tanner Lifted Product construction uses the lps Integer Circle Three Distinct distance bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSIntegerThreeSquareCount.lean#L116-L139
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSIntegerThreeSquareCount.lean#L116-L139

import Definitions.hex_af.hex_73.Def_QEC_Coding_ExpanderCodes_LPSTraceQuadraticForm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
import Definitions.hex_72.hex_14.Def_QEC_Coding_ExpanderCodes_LPSIntegerThreeSquareCount
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsIntegerCircleThreeDistinct_distance_bound
    (a b c : ℤ × ℤ) (n L : ℤ) (hn : 0 ≤ n)
    (ha : a.1^2+a.2^2=n) (hb : b.1^2+b.2^2=n) (hc : c.1^2+c.2^2=n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (habL : lpsIntegerCircleSquaredDistance a b ≤ 2*L^2)
    (hacL : lpsIntegerCircleSquaredDistance a c ≤ 2*L^2)
    (hbcL : lpsIntegerCircleSquaredDistance b c ≤ 2*L^2) : n ≤ 2*L^6 := by sorry
