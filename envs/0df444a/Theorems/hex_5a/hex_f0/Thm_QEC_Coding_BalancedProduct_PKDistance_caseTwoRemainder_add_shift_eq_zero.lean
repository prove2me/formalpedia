-- Prove2me | Theorems.hex_5a.hex_f0.Thm_QEC_Coding_BalancedProduct_PKDistance_caseTwoRemainder_add_shift_eq_zero
-- name    : QEC.Coding.BalancedProduct.PKDistance.caseTwoRemainder_add_shift_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:59:51.189193+00:00
-- url     : https://prove2.me/theorems/5af03781-26db-4613-9196-197832b7f75a
-- title:
--   PKDistance: case Two Remainder add shift eq zero
-- statement:
--   For a concrete cycle with `u=(1+x)h`, the residual vertical word is
--   invariant under the cyclic generator.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L878-L904
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L878-L904

import Definitions.hex_79.hex_60.Def_QEC_Coding_BalancedProduct_HorizontalSubsystem
import Definitions.hex_46.hex_cc.Def_QEC_Coding_BalancedProduct_LiftedProductDuality
import Definitions.hex_48.hex_79.Def_QEC_Coding_BalancedProduct_TannerExpansion
import Definitions.hex_60.hex_fc.Def_QEC_Coding_CodeReduction_Classical_Distance
import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
import Definitions.hex_5b.hex_17.Def_QEC_Coding_BalancedProduct_PKDistance
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.PKDistance
open QEC.Coding
universe u v w

theorem QEC.Coding.BalancedProduct.PKDistance.caseTwoRemainder_add_shift_eq_zero
    {G aRow aCol : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype aRow] [DecidableEq aRow]
    [Fintype aCol] [DecidableEq aCol]
    (A : Matrix aRow aCol (MonoidAlgebra (ZMod 2) G)) (x : G)
    (z : Word (ZMod 2)
      (LiftedProduct.QubitIndex aRow aCol Unit Unit G))
    (hz : LiftedProduct.boundary1
      (Cyclic.liftedProductData A x) z = 0)
    (h : Word (ZMod 2) (aCol × G))
    (hu : horizontalPart z = h + cyclicShift x h) :
    caseTwoRemainder A z h + cyclicShift x (caseTwoRemainder A z h) = 0 := by sorry
