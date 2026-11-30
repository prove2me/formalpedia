-- Prove2me | Theorems.hex_61.hex_75.Thm_TunnellMap_Examples41_runWithTrace_terminalRun_41
-- name    : TunnellMap.Examples41.runWithTrace_terminalRun_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:34:36.056588+00:00
-- url     : https://prove2.me/theorems/6175b0ce-d354-5138-bf60-c70883b8156f
-- title:
--   Examples41: run With Trace terminal Run 41
-- statement:
--   **Erasing the instrumentation gives the terminal executable run.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Trace.lean#L41-L43
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Trace.lean#L41-L43

import Definitions.hex_0e.hex_46.Def_TunnellMap_RecordTrace
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.runWithTrace_terminalRun_41 :
    (runWithTrace framesK41 8 init41).1 = terminalRunExec (framesExec squarefree41) := by sorry
