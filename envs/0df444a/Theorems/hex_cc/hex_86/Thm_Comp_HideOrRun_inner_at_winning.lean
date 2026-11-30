-- Prove2me | Theorems.hex_cc.hex_86.Thm_Comp_HideOrRun_inner_at_winning
-- name    : Comp.HideOrRun.inner_at_winning
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T00:01:16.795911+00:00
-- url     : https://prove2.me/theorems/cc86aa80-bcce-424d-87b1-75ce84237628
-- title:
--   Hide Or Run: inner at winning
-- statement:
--   And the outer chain has stopped: `winning` is its own `μX` fixed point.
--
--   Source: https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Comp/HideOrRunQ.lean#L275-L277
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Comp/HideOrRunQ.lean#L275-L277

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

theorem Comp.HideOrRun.inner_at_winning :
    ((game.toCSG game_wf).LFInner ↑target ↑winning).lfp = (↑winning : Set HR) := by sorry
