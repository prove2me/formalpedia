-- Prove2me | Theorems.hex_48.hex_c6.Thm_Csg_skirmish_univ_le_LFV_safe_safe_safe_home
-- name    : Csg.skirmish_univ_le_LFV_safe_safe_safe_home
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T23:23:42.555168+00:00
-- url     : https://prove2.me/theorems/48c68924-cb04-49b0-9675-20c8edf28aa2
-- title:
--   Csg: skirmish univ le LFV safe safe safe home
-- statement:
--   **The payoff, the dual case at `home`.**
--
--   Source: https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L1113-L1117
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L1113-L1117

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
set_option autoImplicit true
open Csg

theorem Csg.skirmish_univ_le_LFV_safe_safe_safe_home :
    (Set.univ : Set SoldierMove) ≤
      skirmishCSG.LFV skirmishSafe skirmishSafe skirmishSafe SkirmishPos.home := by sorry
