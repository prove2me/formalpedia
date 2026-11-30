-- Prove2me | Theorems.hex_86.hex_0b.Thm_QEC_Coding_TannerLiftedProduct_lpsSparseXRow_value_inl
-- name    : QEC.Coding.TannerLiftedProduct.lpsSparseXRow_value_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T10:12:22.45372+00:00
-- url     : https://prove2.me/theorems/860b1aef-2f56-4a9f-b1da-bb65b87c9da6
-- title:
--   Tanner Lifted Product: lps Sparse XRow value inl
-- statement:
--   The Tanner Lifted Product construction uses the lps Sparse XRow value inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSSparseCSS.lean#L105-L114
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSSparseCSS.lean#L105-L114

import Definitions.hex_27.hex_da.Def_QEC_Coding_ExpanderCodes_LPSEffectivePrime
import Definitions.hex_0b.hex_bd.Def_QEC_Coding_ExpanderCodes_TannerLiftedProduct
import Mathlib.Data.List.OfFn
import Definitions.hex_b2.hex_ec.Def_QEC_Coding_ExpanderCodes_LPSSparseCSS
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_980d0372b5_23

theorem QEC.Coding.TannerLiftedProduct.lpsSparseXRow_value_inl {q D r r' : ℕ} [Fact q.Prime] {F : Type} [Field F]
    (label : Fin D → LPSSparseGroupIndex q) (h : Matrix (Fin r) (Fin D) F)
    (h' : Matrix (Fin r') (Fin D) F) (row : LPSSparseXIndex q D r)
    (ac br : Fin D) (gi : LPSSparseGroupIndex q) :
    lpsSparseRowValue (lpsSparseXRow label h h' row) (Sum.inl (ac, br, gi)) =
      if row.2.1 = br ∧ lpsPSLIndexMul q row.2.2
          (lpsPSLIndexInv q (lpsSparseVoltage label (finProdFinEquiv.symm row.1).1 ac)) = gi
      then h (finProdFinEquiv.symm row.1).2 ac else 0 := by sorry
