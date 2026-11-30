-- Prove2me | Theorems.hex_7d.hex_61.Thm_TunnellMap_Examples41_residualMap_41
-- name    : TunnellMap.Examples41.residualMap_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:48:48.862843+00:00
-- url     : https://prove2.me/theorems/7d61314a-b7a8-58b1-b922-35473215a188
-- title:
--   Examples41: residual Map 41
-- statement:
--   **The executable residual matching at `n = 41`.**  The signed images are
--   `-t1, -t2, t4, t3`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L90-L103
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L90-L103

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.residualMap_41 :
    residualMapExec41 s1 = negAResidual t1 ∧
      residualMapExec41 s2 = negAResidual t2 ∧
      residualMapExec41 s3 = t4 ∧
      residualMapExec41 s4 = t3 := by sorry
