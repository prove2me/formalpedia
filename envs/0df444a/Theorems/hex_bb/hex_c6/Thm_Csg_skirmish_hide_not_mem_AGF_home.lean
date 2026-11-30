-- Prove2me | Theorems.hex_bb.hex_c6.Thm_Csg_skirmish_hide_not_mem_AGF_home
-- name    : Csg.skirmish_hide_not_mem_AGF_home
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T01:20:16.595545+00:00
-- url     : https://prove2.me/theorems/bbc67c80-325c-4906-98ff-b1c7cdafbfce
-- title:
--   Csg: skirmish hide not mem AGF home
-- statement:
--   **The headline false result.** `<<p1>> almost [ G F s=2 ]`: from `hide`, the soldier canNOT
--       force visiting `home` infinitely often almost surely -- the second half of the almost-vs-limit
--       Büchi divergence.
--
--   Source: https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L1330-L1333
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L1330-L1333

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
set_option autoImplicit true
open Csg

theorem Csg.skirmish_hide_not_mem_AGF_home :
    SkirmishPos.hide ∉ skirmishCSG.AGF ({SkirmishPos.home} : Set SkirmishPos) := by sorry
