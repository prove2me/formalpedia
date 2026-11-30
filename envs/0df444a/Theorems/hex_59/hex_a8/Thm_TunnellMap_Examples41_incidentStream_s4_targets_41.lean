-- Prove2me | Theorems.hex_59.hex_a8.Thm_TunnellMap_Examples41_incidentStream_s4_targets_41
-- name    : TunnellMap.Examples41.incidentStream_s4_targets_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:37.969232+00:00
-- url     : https://prove2.me/theorems/59a82ac6-6190-56b0-8f20-1cc8b8216354
-- title:
--   Examples41: incident Stream s4 targets 41
-- statement:
--   The `s4` incident stream.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L182-L188
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L182-L188

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.incidentStream_s4_targets_41 :
    (incidentStream pos41 s4 (framesExec squarefree41 s4)).map
        (orbitTargetLift pos41) =
      [residualTargetLift t3, residualTargetLift t2, residualTargetLift t4,
       residualTargetLift t1] := by sorry
