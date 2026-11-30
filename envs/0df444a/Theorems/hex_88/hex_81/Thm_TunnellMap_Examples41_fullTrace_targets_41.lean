-- Prove2me | Theorems.hex_88.hex_81.Thm_TunnellMap_Examples41_fullTrace_targets_41
-- name    : TunnellMap.Examples41.fullTrace_targets_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:30:34.638492+00:00
-- url     : https://prove2.me/theorems/8881da3b-c761-50b9-853d-5a0f21d72201
-- title:
--   Examples41: full Trace targets 41
-- statement:
--   The targets of the four generated rows, named by the manuscript's
--   `t1, …, t4`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L97-L113
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L97-L113

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.fullTrace_targets_41 :
    (fullTrace s1 (framesExec squarefree41 s1)).map IncidentRecord.target =
        [residualTargetLift t1, residualTargetLift t3, residualTargetLift t2,
         residualTargetLift t4] ∧
      (fullTrace s2 (framesExec squarefree41 s2)).map IncidentRecord.target =
        [residualTargetLift t1, residualTargetLift t4, residualTargetLift t2,
         residualTargetLift t3] ∧
      (fullTrace s3 (framesExec squarefree41 s3)).map IncidentRecord.target =
        [residualTargetLift t4, residualTargetLift t2, residualTargetLift t3,
         residualTargetLift t1] ∧
      (fullTrace s4 (framesExec squarefree41 s4)).map IncidentRecord.target =
        [residualTargetLift t3, residualTargetLift t2, residualTargetLift t4,
         residualTargetLift t1] := by sorry
