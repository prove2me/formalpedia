-- Prove2me | Theorems.hex_9b.hex_d3.Thm_TunnellMap_Examples41_incidentStream_s2_keys_41
-- name    : TunnellMap.Examples41.incidentStream_s2_keys_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:30:53.871704+00:00
-- url     : https://prove2.me/theorems/9bd35659-5c03-58bc-9c06-8aa8f7e98b4c
-- title:
--   Examples41: incident Stream s2 keys 41
-- statement:
--   The `s2` incident-stream edge keys.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L155-L161
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L155-L161

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.incidentStream_s2_keys_41 :
    (incidentStream pos41 s2 (framesExec squarefree41 s2)).map
        (orbitEdgeKey pos41 ((bResidualInvolution 41).orbit s2)) =
      [representativeEdgeKey s2 t1, representativeEdgeKey s2 t4,
       representativeEdgeKey s2 t2, representativeEdgeKey s2 t3] := by sorry
