-- Prove2me | Theorems.hex_50.hex_9e.Thm_QEC_Coding_BalancedProduct_LiftedProductDuality_dualData_dualData
-- name    : QEC.Coding.BalancedProduct.LiftedProductDuality.dualData_dualData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T18:06:43.240074+00:00
-- url     : https://prove2.me/theorems/509e9d7c-5e56-4a31-86af-0c53be09556b
-- title:
--   Lifted Product Duality: dual Data dual Data
-- statement:
--   The Lifted Product Duality construction uses the dual Data dual Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/LiftedProductDuality.lean#L92-L98
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/LiftedProductDuality.lean#L92-L98

import Definitions.hex_d0.hex_14.Def_QEC_Coding_ChainComplex_Cohomology
import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_af.hex_94.Def_QEC_Coding_BalancedProduct_Cyclic
import Definitions.hex_46.hex_cc.Def_QEC_Coding_BalancedProduct_LiftedProductDuality
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.LiftedProductDuality
open QEC.Coding
universe u v

theorem QEC.Coding.BalancedProduct.LiftedProductDuality.dualData_dualData
    {F G aRow aCol bRow bCol : Type*}
    [Semiring F] [Group G]
    (D : LiftedProduct.Data F G aRow aCol bRow bCol) :
    dualData (dualData D) = D := by sorry
