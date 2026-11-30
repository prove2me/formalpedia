-- Prove2me | Theorems.hex_b6.hex_36.Thm_QEC_Coding_BalancedProduct_PKDistance_tannerAction_constantOrbitWord
-- name    : QEC.Coding.BalancedProduct.PKDistance.tannerAction_constantOrbitWord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:02:57.122547+00:00
-- url     : https://prove2.me/theorems/b6363017-1ab8-4671-9e3a-a624ad35b627
-- title:
--   PKDistance: tanner Action constant Orbit Word
-- statement:
--   The lifted Tanner action on a constant orbit word is the constant lift of
--   the augmented quotient boundary.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L545-L558
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L545-L558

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

theorem QEC.Coding.BalancedProduct.PKDistance.tannerAction_constantOrbitWord
    {G aRow aCol : Type} [Group G] [Fintype G] [DecidableEq G]
    [Fintype aRow] [DecidableEq aRow]
    [Fintype aCol] [DecidableEq aCol]
    (A : Matrix aRow aCol (MonoidAlgebra (ZMod 2) G))
    (z : Word (ZMod 2) aCol) :
    tannerAction A (constantOrbitWord (G := G) z) =
      constantOrbitWord (G := G) (HorizontalSubsystem.quotientBoundary A z) := by sorry
