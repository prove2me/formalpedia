-- Prove2me | Theorems.hex_b9.hex_cf.Thm_PositivityTheory_ThKW_weilEx
-- name    : PositivityTheory.ThKW.weilEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:33:55.956312+00:00
-- url     : https://prove2.me/theorems/b9cfcd68-50c7-5e3f-87f8-b04db957c370
-- title:
--   Th KW: weil Ex
-- statement:
--   The Th KW construction uses the weil Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/WeilEx.lean#L3-L3
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/WeilEx.lean#L3-L3

import Definitions.hex_ba.hex_73.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_WeilEx
import Definitions.hex_b0.hex_a7.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilEx
import Theorems.hex_20.hex_fa.Thm_PositivityTheory_ThKW_S_weilEx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem PositivityTheory.ThKW.weilEx : PositivityTheory.ThKG.Tow.WeilEx := by sorry
