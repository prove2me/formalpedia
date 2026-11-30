-- Prove2me | Theorems.hex_61.hex_ae.Thm_QEC_Coding_BalancedProduct_PKDistance_HammingWeight_cyclicPrefix_card
-- name    : QEC.Coding.BalancedProduct.PKDistance.HammingWeight_cyclicPrefix_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:05:57.037695+00:00
-- url     : https://prove2.me/theorems/61aef023-cc10-4ee5-aaf8-3e0157ef6de9
-- title:
--   PKDistance: Hamming Weight cyclic Prefix card
-- statement:
--   The full canonical prefix has exactly `q` copies of every nonzero fibre
--   sum.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L1763-L1776
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L1763-L1776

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

theorem QEC.Coding.BalancedProduct.PKDistance.HammingWeight_cyclicPrefix_card
    {I : Type u} [Fintype I] (q : Nat) [NeZero q]
    (z : Word (ZMod 2) (I × Cyclic.CyclicGroup q)) :
    HammingWeight (cyclicPrefix (Cyclic.cyclicGenerator q) q z) =
      q * HammingWeight (fibreSum z) := by sorry
