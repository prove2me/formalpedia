-- Prove2me | Theorems.hex_7f.hex_6f.Thm_TunnellMap_Examples41_daTrace_41
-- name    : TunnellMap.Examples41.daTrace_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:42:55.148173+00:00
-- url     : https://prove2.me/theorems/7f6ff2ce-22da-4354-9700-a894ad9ce2a9
-- title:
--   Examples41: da Trace 41
-- statement:
--   **The actual `n = 41` deferred-acceptance trace.**  Six proposals, in the
--   order in which the machine makes them.  The left-hand side is the real
--   instrumented run; the right-hand side is the manuscript's displayed trace.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Trace.lean#L51-L60
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Trace.lean#L51-L60

import Definitions.hex_0e.hex_46.Def_TunnellMap_RecordTrace
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.daTrace_41 :
    daEvents41 =
      [⟨s1, ⟨-4, -3, 0⟩, key41 5 1 (-1) (-1), -1, DAOutcome.accept⟩,
       ⟨s2, ⟨-4, -3, 0⟩, key41 5 1 (-1) 1, -1, DAOutcome.reject⟩,
       ⟨s3, ⟨0, -3, 4⟩, key41 5 1 (-1) (-1), 1, DAOutcome.accept⟩,
       ⟨s4, ⟨0, -3, -4⟩, key41 5 1 (-1) 1, 1, DAOutcome.accept⟩,
       ⟨s2, ⟨0, -3, 4⟩, key41 5 1 1 1, -1, DAOutcome.reject⟩,
       ⟨s2, ⟨-4, 3, 0⟩, key41 20 1 (-4) 1, -1, DAOutcome.accept⟩] := by sorry
