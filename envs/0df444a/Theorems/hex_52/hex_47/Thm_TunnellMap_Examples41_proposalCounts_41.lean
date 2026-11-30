-- Prove2me | Theorems.hex_52.hex_47.Thm_TunnellMap_Examples41_proposalCounts_41
-- name    : TunnellMap.Examples41.proposalCounts_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:50:33.042933+00:00
-- url     : https://prove2.me/theorems/52475a0b-b2eb-5952-9dfb-217da5587201
-- title:
--   Examples41: proposal Counts 41
-- statement:
--   **The proposal counts of the four sources:** `(1, 3, 1, 1)`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L176-L180
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L176-L180

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.proposalCounts_41 :
    (sourceRosterExec 41).map proposalCount41 = [1, 3, 1, 1] := by sorry
