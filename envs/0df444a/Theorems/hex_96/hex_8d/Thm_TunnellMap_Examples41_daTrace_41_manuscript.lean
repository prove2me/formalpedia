-- Prove2me | Theorems.hex_96.hex_8d.Thm_TunnellMap_Examples41_daTrace_41_manuscript
-- name    : TunnellMap.Examples41.daTrace_41_manuscript
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:55.748134+00:00
-- url     : https://prove2.me/theorems/968d3cda-35ed-57e4-bd9c-45755ae2dfdd
-- title:
--   Examples41: da Trace 41 manuscript
-- statement:
--   **The trace in the manuscript's notation:**
--   `s1 → t1`, `s2 → t1` (rejected), `s3 → t4`, `s4 → t3`, `s2 → t4` (rejected),
--   `s2 → t2`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Trace.lean#L65-L75
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Trace.lean#L65-L75

import Definitions.hex_0e.hex_46.Def_TunnellMap_RecordTrace
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.daTrace_41_manuscript :
    daEvents41.map (fun e => (e.proposer, e.target, e.outcome)) =
      [(s1, residualTargetLift t1, DAOutcome.accept),
       (s2, residualTargetLift t1, DAOutcome.reject),
       (s3, residualTargetLift t4, DAOutcome.accept),
       (s4, residualTargetLift t3, DAOutcome.accept),
       (s2, residualTargetLift t4, DAOutcome.reject),
       (s2, residualTargetLift t2, DAOutcome.accept)] := by sorry
