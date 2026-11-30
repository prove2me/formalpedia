-- Prove2me | Theorems.hex_9e.hex_ee.Thm_Comp_HideOrRun_afStepF_eq
-- name    : Comp.HideOrRun.afStepF_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T23:50:19.507476+00:00
-- url     : https://prove2.me/theorems/9eeec387-e0a0-453c-8cfa-67b652790066
-- title:
--   Hide Or Run: af Step F eq
-- statement:
--   The Hide Or Run construction uses the af Step F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Comp/HideOrRunQ.lean#L305-L308
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Comp/HideOrRunQ.lean#L305-L308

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

theorem Comp.HideOrRun.afStepF_eq (b y : Finset HR) : game.afStepF b y = afStepC b y := by sorry
