-- Prove2me | Theorems.hex_b0.hex_fd.Thm_QEC_Coding_BalancedProduct_PKDistance_HammingWeight_precomp_equiv
-- name    : QEC.Coding.BalancedProduct.PKDistance.HammingWeight_precomp_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:58:46.197464+00:00
-- url     : https://prove2.me/theorems/b0fde7a4-8945-4940-93fc-eec3eb299a28
-- title:
--   PKDistance: Hamming Weight precomp equiv
-- statement:
--   Hamming weight is invariant under a bijective reindexing of coordinates.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L24-L36
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BalancedProduct/PKDistance.lean#L24-L36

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

theorem QEC.Coding.BalancedProduct.PKDistance.HammingWeight_precomp_equiv
    {F : Type u} [Zero F] [DecidableEq F]
    {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (z : Word F ι) :
    HammingWeight (fun k => z (e k)) = HammingWeight z := by sorry
