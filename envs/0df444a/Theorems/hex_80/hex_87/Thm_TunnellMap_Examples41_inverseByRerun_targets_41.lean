-- Prove2me | Theorems.hex_80.hex_87.Thm_TunnellMap_Examples41_inverseByRerun_targets_41
-- name    : TunnellMap.Examples41.inverseByRerun_targets_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:41:54.425045+00:00
-- url     : https://prove2.me/theorems/8087b377-243a-4918-b963-4b6111594636
-- title:
--   Examples41: inverse By Rerun targets 41
-- statement:
--   The inverse-by-rerun values of the four residual targets themselves.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L155-L167
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L155-L167

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.inverseByRerun_targets_41 :
    (targetRosterExec 41).map (fun t => residualSourceLift (inverseExec41 t)) =
      [⟨2, 5, 2⟩, ⟨2, 5, -2⟩, ⟨-2, 5, 2⟩, ⟨-2, 5, -2⟩] := by sorry
