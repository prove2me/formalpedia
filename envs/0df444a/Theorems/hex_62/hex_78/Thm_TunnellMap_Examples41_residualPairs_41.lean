-- Prove2me | Theorems.hex_62.hex_78.Thm_TunnellMap_Examples41_residualPairs_41
-- name    : TunnellMap.Examples41.residualPairs_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:58:48.84231+00:00
-- url     : https://prove2.me/theorems/6278b2a4-a507-5b45-b32d-0ee2317c6c77
-- title:
--   Examples41: residual Pairs 41
-- statement:
--   **The four manuscript residual pairs, with signs.**  In the manuscript's
--   lifted coordinates the matching is
--   `(-2,-5,-2) ↔ (4,3,0)`, `(-2,-5,2) ↔ (4,-3,0)`,
--   `(-2,5,-2) ↔ (0,-3,4)`, `(-2,5,2) ↔ (0,-3,-4)`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L122-L131
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L122-L131

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.residualPairs_41 :
    (sourceRosterExec 41).map
        (fun s => (residualSourceLift s, residualTargetLift (residualMapExec41 s))) =
      [(⟨-2, -5, -2⟩, ⟨4, 3, 0⟩), (⟨-2, -5, 2⟩, ⟨4, -3, 0⟩),
       (⟨-2, 5, -2⟩, ⟨0, -3, 4⟩), (⟨-2, 5, 2⟩, ⟨0, -3, -4⟩)] := by sorry
