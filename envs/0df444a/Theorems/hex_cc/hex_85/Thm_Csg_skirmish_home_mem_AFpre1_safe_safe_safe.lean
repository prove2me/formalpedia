-- Prove2me | Theorems.hex_cc.hex_85.Thm_Csg_skirmish_home_mem_AFpre1_safe_safe_safe
-- name    : Csg.skirmish_home_mem_AFpre1_safe_safe_safe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T23:19:15.111267+00:00
-- url     : https://prove2.me/theorems/cc8577bb-2be8-4c47-b730-8c48429d800d
-- title:
--   Csg: skirmish home mem AFpre1 safe safe safe
-- statement:
--   The Csg construction uses the skirmish home mem AFpre1 safe safe safe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L752-L754
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L752-L754

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
set_option autoImplicit true
open Csg

theorem Csg.skirmish_home_mem_AFpre1_safe_safe_safe :
    SkirmishPos.home ∈ skirmishCSG.AFpre1 skirmishSafe skirmishSafe skirmishSafe := by sorry
