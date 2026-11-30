-- Prove2me | Theorems.hex_6e.hex_4b.Thm_TunnellMap_Examples41_residualMap_41_coords
-- name    : TunnellMap.Examples41.residualMap_41_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:48:48.861588+00:00
-- url     : https://prove2.me/theorems/6e4bc6fc-ed2a-581b-89b8-1a1e9b1fc2c1
-- title:
--   Examples41: residual Map 41 coords
-- statement:
--   **The four manuscript residual pairs, in original coordinates.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L106-L116
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L106-L116

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.residualMap_41_coords :
    (residualMapExec41 s1).1.1 = ⟨4, 3, 0⟩ ∧
      (residualMapExec41 s2).1.1 = ⟨4, -3, 0⟩ ∧
      (residualMapExec41 s3).1.1 = ⟨0, -3, 1⟩ ∧
      (residualMapExec41 s4).1.1 = ⟨0, -3, -1⟩ := by sorry
