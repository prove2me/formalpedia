-- Prove2me | Theorems.hex_d7.hex_7c.Thm_TunnellMap_Examples41_incidentStream_s2_targets_41
-- name    : TunnellMap.Examples41.incidentStream_s2_targets_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:30:33.444254+00:00
-- url     : https://prove2.me/theorems/d77c9210-f395-564a-afdd-cbdb29b41413
-- title:
--   Examples41: incident Stream s2 targets 41
-- statement:
--   **The complete generated `s2` row *is* the `s2` incident stream.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L146-L152
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L146-L152

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.incidentStream_s2_targets_41 :
    (incidentStream pos41 s2 (framesExec squarefree41 s2)).map
        (orbitTargetLift pos41) =
      [residualTargetLift t1, residualTargetLift t4, residualTargetLift t2,
       residualTargetLift t3] := by sorry
