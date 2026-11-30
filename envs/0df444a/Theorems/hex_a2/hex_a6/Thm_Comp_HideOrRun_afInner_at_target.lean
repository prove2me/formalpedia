-- Prove2me | Theorems.hex_a2.hex_a6.Thm_Comp_HideOrRun_afInner_at_target
-- name    : Comp.HideOrRun.afInner_at_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T00:03:21.89779+00:00
-- url     : https://prove2.me/theorems/a2a6693a-3581-43da-bdad-3ea2f073cb87
-- title:
--   Hide Or Run: af Inner at target
-- statement:
--   And the outer chain has stopped.
--
--   Source: https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Comp/HideOrRunQ.lean#L340-L343
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Comp/HideOrRunQ.lean#L340-L343

import Definitions.hex_60.hex_52.Def_Comp_ModelData
import Definitions.hex_2e.hex_09.Def_Comp_Objective
import Definitions.hex_b8.hex_95.Def_Comp_QualitativeAlmostFinset
import Definitions.hex_3a.hex_24.Def_Comp_QualitativeLimitReach
import Definitions.hex_6b.hex_4f.Def_Comp_HideOrRunQ
set_option autoImplicit true
set_option linter.hashCommand false
open Comp
open Csg
open Comp.HideOrRun

theorem Comp.HideOrRun.afInner_at_target :
    ((game.toCSG game_wf).AFInner ↑target ↑target).lfp = (↑target : Set HR) := by sorry
