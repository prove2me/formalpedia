-- Prove2me | Theorems.hex_6e.hex_e7.Thm_Csg_skirmish_safe_subset_LFpre1_empty_safe_safe
-- name    : Csg.skirmish_safe_subset_LFpre1_empty_safe_safe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T23:22:03.801038+00:00
-- url     : https://prove2.me/theorems/6ee774a4-78c6-4366-abfb-5902c651a788
-- title:
--   Csg: skirmish safe subset LFpre1 empty safe safe
-- statement:
--   The Csg construction uses the skirmish safe subset LFpre1 empty safe safe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L981-L987
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L981-L987

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
set_option autoImplicit true
open Csg

theorem Csg.skirmish_safe_subset_LFpre1_empty_safe_safe :
    skirmishSafe ⊆ skirmishCSG.LFpre1 (∅ : Set SkirmishPos) skirmishSafe skirmishSafe := by sorry
