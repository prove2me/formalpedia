-- Prove2me | Theorems.hex_d6.hex_d7.Thm_LateralTheory_EtaleFoundations_tt_twist_side_of
-- name    : LateralTheory.EtaleFoundations.tt_twist_side_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:41:25.094132+00:00
-- url     : https://prove2.me/theorems/d6d7f5cc-a4d4-5e61-a6df-3e4b635329b3
-- title:
--   Etale Foundations: tt twist side of
-- statement:
--   The Etale Foundations construction uses the tt twist side of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTwistSidePf.lean#L203-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TtTwistSidePf.lean#L203-L206

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_aa.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTwistedResolutionOfExistenceBoundAndS
import Definitions.hex_ba.hex_13.Def_Development_EtaleCohomology_TateTwists_EtaleTensorHomDescendsAlongTensorPairing
import Definitions.hex_2f.hex_69.Def_Development_EtaleCohomology_TateTwists_TtTwistSidePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct

theorem LateralTheory.EtaleFoundations.tt_twist_side_of (htm : LateralTheory.EtaleFoundations.TwSide.tw_mul) (htf : LateralTheory.EtaleFoundations.TwSide.tw_flat)
    (hfl : LateralTheory.EtaleFoundations.TwSide.flip_ex) (hqis : LateralTheory.EtaleFoundations.TwSide.tens_qis) : LateralTheory.EtaleFoundations.tt_twist_side := by sorry
