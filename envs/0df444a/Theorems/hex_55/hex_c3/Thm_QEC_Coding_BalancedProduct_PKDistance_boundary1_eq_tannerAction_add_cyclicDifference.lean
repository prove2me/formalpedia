-- Prove2me | Theorems.hex_55.hex_c3.Thm_QEC_Coding_BalancedProduct_PKDistance_boundary1_eq_tannerAction_add_cyclicDifference
-- name    : QEC.Coding.BalancedProduct.PKDistance.boundary1_eq_tannerAction_add_cyclicDifference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:03:08.409993+00:00
-- url     : https://prove2.me/theorems/55c34828-940b-4d51-b772-2afb77f355e2
-- title:
--   PKDistance: boundary1 eq tanner Action add cyclic Difference
-- statement:
--   Coordinatewise decomposition of the concrete cyclic lifted-product
--   boundary into the Tanner action on the horizontal block and `1+x` on the
--   vertical block.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L751-L775
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L751-L775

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

theorem QEC.Coding.BalancedProduct.PKDistance.boundary1_eq_tannerAction_add_cyclicDifference
    {G aRow aCol : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype aRow] [DecidableEq aRow]
    [Fintype aCol] [DecidableEq aCol]
    (A : Matrix aRow aCol (MonoidAlgebra (ZMod 2) G)) (x : G)
    (z : Word (ZMod 2)
      (LiftedProduct.QubitIndex aRow aCol Unit Unit G))
    (r : aRow) (go : G) :
    LiftedProduct.boundary1 (Cyclic.liftedProductData A x) z
        (r, (), go) =
      tannerAction A (horizontalPart z) (r, go) +
        (verticalPart z + cyclicShift x (verticalPart z)) (r, go) := by sorry
