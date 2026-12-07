-- Prove2me | Theorems.hex_65.hex_fb.Thm_UpperTheory_GalS_CarUAlt_localGlobalAboveL
-- name    : UpperTheory.GalS.CarUAlt.localGlobalAboveL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:56.119471+00:00
-- url     : https://prove2.me/theorems/65fbfefb-1a96-5d4f-8356-817ada4bd927
-- title:
--   Car UAlt: local Global Above L
-- statement:
--   The Car UAlt construction uses the local Global Above L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AlLocalGlobalAboveLPstlocalGlobalAboveL.lean#L3-L3
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AlLocalGlobalAboveLPstlocalGlobalAboveL.lean#L3-L3

import Definitions.hex_bf.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_CuspOfPair
import Definitions.hex_a4.hex_63.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AlLocalGlobalAboveLPstlocalGlobalAboveL
import Theorems.hex_62.hex_72.Thm_GlobalTheory_Published_LocalGlobalAboveLPst_localGlobalAboveL
import Theorems.hex_ce.hex_5d.Thm_UpperTheory_GalS_carId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.GalS.CarUAlt.localGlobalAboveL : type_of% (@UpperTheory.GalS.carId) := by sorry
