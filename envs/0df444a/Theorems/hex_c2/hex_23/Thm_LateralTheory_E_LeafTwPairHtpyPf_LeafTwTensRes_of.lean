-- Prove2me | Theorems.hex_c2.hex_23.Thm_LateralTheory_E_LeafTwPairHtpyPf_LeafTwTensRes_of
-- name    : LateralTheory.E.LeafTwPairHtpyPf.LeafTwTensRes_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:42.813703+00:00
-- url     : https://prove2.me/theorems/c2234705-bcb4-5bc8-a82f-b428421c2787
-- title:
--   Leaf Tw Pair Htpy Pf: Leaf Tw Tens Res of
-- statement:
--   The Leaf Tw Pair Htpy Pf construction uses the Leaf Tw Tens Res of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistTensorRestriction.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistTensorRestriction.lean#L49-L53

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_fc.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_TwistTensorRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.E.ZModFlatnessFromBaerCriterion

theorem LateralTheory.E.LeafTwPairHtpyPf.LeafTwTensRes_of (h97 : TensTwRes) (hA : LeafInjSecInj) (hB : LeafInjFlatZMod) :
    LateralTheory.E.LeafTwPairHtpyPf.LeafTwTensRes := by sorry
