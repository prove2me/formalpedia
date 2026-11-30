-- Prove2me | Theorems.hex_bc.hex_67.Thm_TunnellMap_Examples41_parkingBound_41
-- name    : TunnellMap.Examples41.parkingBound_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:40:38.427201+00:00
-- url     : https://prove2.me/theorems/bc67a1f7-612b-5103-8de5-6c1de1adf247
-- title:
--   Examples41: parking Bound 41
-- statement:
--   **The triangular bound at `n = 41`:** with four sources the worst case is
--   `4 * 5 / 2 = 10`, and the actual total is `6 ≤ 10`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L196-L200
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L196-L200

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.parkingBound_41 :
    ((sourceRosterExec 41).map proposalCount41).sum ≤
      (sourceRosterExec 41).length * ((sourceRosterExec 41).length + 1) / 2 := by sorry
