-- Prove2me | Theorems.hex_c0.hex_24.Thm_TunnellMap_Examples41_parkingTotal_41
-- name    : TunnellMap.Examples41.parkingTotal_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:50:26.594548+00:00
-- url     : https://prove2.me/theorems/c0240286-3337-5008-b52d-9100f0037887
-- title:
--   Examples41: parking Total 41
-- statement:
--   **The total number of proposals is six.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L190-L192
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L190-L192

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.parkingTotal_41 : ((sourceRosterExec 41).map proposalCount41).sum = 6 := by sorry
