-- Prove2me | Theorems.hex_93.hex_64.Thm_GlobalTheory_ThK_Dbl_badFactor
-- name    : GlobalTheory.ThK.Dbl.badFactor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:58:04.681485+00:00
-- url     : https://prove2.me/theorems/9364aa19-3f54-522d-82a1-f6618a990152
-- title:
--   Dbl: bad Factor
-- statement:
--   The Dbl construction uses the bad Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BadFin.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BadFin.lean#L9-L9

import Definitions.hex_ac.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFactor
import Definitions.hex_7e.hex_35.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PresDOf
import Definitions.hex_70.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NearUnits
import Definitions.hex_a6.hex_d2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RatEquiv
import Definitions.hex_81.hex_4b.Def_Development_WeilBound_ThetaLifts_TowerModels_StabEx
import Definitions.hex_6c.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl

theorem GlobalTheory.ThK.Dbl.badFactor : BadFactor := by sorry
