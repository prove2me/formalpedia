-- Prove2me | Theorems.hex_87.hex_c6.Thm_QEC_Coding_BalancedProduct_PKDistance_tannerAction_cyclicPrefix
-- name    : QEC.Coding.BalancedProduct.PKDistance.tannerAction_cyclicPrefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:02:59.636338+00:00
-- url     : https://prove2.me/theorems/87c6d917-abb1-4c5f-a764-0ddfd989d7e0
-- title:
--   PKDistance: tanner Action cyclic Prefix
-- statement:
--   The Tanner action commutes with every finite cyclic polynomial prefix.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L643-L655
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L643-L655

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

theorem QEC.Coding.BalancedProduct.PKDistance.tannerAction_cyclicPrefix
    {G aRow aCol : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype aRow] [DecidableEq aRow]
    [Fintype aCol] [DecidableEq aCol]
    (A : Matrix aRow aCol (MonoidAlgebra (ZMod 2) G))
    (x : G) (t : Nat) (z : Word (ZMod 2) (aCol × G)) :
    tannerAction A (cyclicPrefix x t z) =
      cyclicPrefix x t (tannerAction A z) := by sorry
