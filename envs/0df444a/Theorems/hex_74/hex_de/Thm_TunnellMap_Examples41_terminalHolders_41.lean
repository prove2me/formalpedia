-- Prove2me | Theorems.hex_74.hex_de.Thm_TunnellMap_Examples41_terminalHolders_41
-- name    : TunnellMap.Examples41.terminalHolders_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:02.937832+00:00
-- url     : https://prove2.me/theorems/74dec21c-b549-5d2f-889c-4c53fe7405d1
-- title:
--   Examples41: terminal Holders 41
-- statement:
--   The held table indexed by the manuscript's `t1, …, t4`: the matching is
--   `s1 ↔ t1`, `s2 ↔ t2`, `s3 ↔ t4`, `s4 ↔ t3`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L69-L84
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L69-L84

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.terminalHolders_41 :
    ((terminalRunExec (framesExec squarefree41)).held
        (residualTargetLift t1)).map Prod.fst = some s1 ∧
      ((terminalRunExec (framesExec squarefree41)).held
        (residualTargetLift t2)).map Prod.fst = some s2 ∧
      ((terminalRunExec (framesExec squarefree41)).held
        (residualTargetLift t3)).map Prod.fst = some s4 ∧
      ((terminalRunExec (framesExec squarefree41)).held
        (residualTargetLift t4)).map Prod.fst = some s3 := by sorry
