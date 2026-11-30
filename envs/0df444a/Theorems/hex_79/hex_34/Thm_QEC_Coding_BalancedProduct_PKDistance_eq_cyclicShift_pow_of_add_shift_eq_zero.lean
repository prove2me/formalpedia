-- Prove2me | Theorems.hex_79.hex_34.Thm_QEC_Coding_BalancedProduct_PKDistance_eq_cyclicShift_pow_of_add_shift_eq_zero
-- name    : QEC.Coding.BalancedProduct.PKDistance.eq_cyclicShift_pow_of_add_shift_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:01:02.725947+00:00
-- url     : https://prove2.me/theorems/79340f69-8b1e-46ae-8ecc-c884ccd115fa
-- title:
--   PKDistance: eq cyclic Shift pow of add shift eq zero
-- statement:
--   Generator invariance propagates to every nonnegative power.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L968-L982
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L968-L982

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

theorem QEC.Coding.BalancedProduct.PKDistance.eq_cyclicShift_pow_of_add_shift_eq_zero
    {I : Type u} {G : Type v} [Group G]
    (x : G) (z : Word (ZMod 2) (I × G))
    (hzero : z + cyclicShift x z = 0) (t : Nat) :
    z = cyclicShift (x ^ t) z := by sorry
