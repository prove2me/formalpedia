-- Prove2me | Theorems.hex_b8.hex_4d.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerNormalGluedToSpecZ_flat
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerNormalGluedToSpecZ_flat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T03:04:17.849846+00:00
-- url     : https://prove2.me/theorems/b84d091f-aecf-45cf-af9d-9fc22a631437
-- title:
--   Tanner Lifted Product: lps Original Integer Normal Glued To Spec Z flat
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Integer Normal Glued To Spec Z flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerFlatModel.lean#L38-L63
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerFlatModel.lean#L38-L63

import Definitions.hex_fc.hex_0a.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerProperModel
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Definitions.hex_84.hex_d4.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerFlatModel
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerNormalGluedToSpecZ_flat (N : ℕ) (hN : 0 < N) :
    Flat (lpsOriginalIntegerNormalGluedToSpecZ N hN) := by sorry
