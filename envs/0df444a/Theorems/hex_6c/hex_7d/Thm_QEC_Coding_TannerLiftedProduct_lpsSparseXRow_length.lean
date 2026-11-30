-- Prove2me | Theorems.hex_6c.hex_7d.Thm_QEC_Coding_TannerLiftedProduct_lpsSparseXRow_length
-- name    : QEC.Coding.TannerLiftedProduct.lpsSparseXRow_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T10:11:45.405695+00:00
-- url     : https://prove2.me/theorems/6c7dc88b-6913-4e4f-89f0-e10f7b3dcb2f
-- title:
--   Tanner Lifted Product: lps Sparse XRow length
-- statement:
--   The Tanner Lifted Product construction uses the lps Sparse XRow length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSSparseCSS.lean#L74-L77
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSSparseCSS.lean#L74-L77

import Definitions.hex_27.hex_da.Def_QEC_Coding_ExpanderCodes_LPSEffectivePrime
import Definitions.hex_0b.hex_bd.Def_QEC_Coding_ExpanderCodes_TannerLiftedProduct
import Mathlib.Data.List.OfFn
import Definitions.hex_b2.hex_ec.Def_QEC_Coding_ExpanderCodes_LPSSparseCSS
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_980d0372b5_23

theorem QEC.Coding.TannerLiftedProduct.lpsSparseXRow_length {q D r r' : ℕ} [Fact q.Prime] {F : Type} [Field F]
    (label : Fin D → LPSSparseGroupIndex q) (h : Matrix (Fin r) (Fin D) F)
    (h' : Matrix (Fin r') (Fin D) F) (row : LPSSparseXIndex q D r) :
    (lpsSparseXRow label h h' row).length = D + 2 * r' := by sorry
