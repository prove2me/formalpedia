-- Prove2me | Theorems.hex_95.hex_89.Thm_TunnellMap_Examples41_fibre_direct_41
-- name    : TunnellMap.Examples41.fibre_direct_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:55:44.919004+00:00
-- url     : https://prove2.me/theorems/95897afa-a881-5aae-8971-97cacd3a7f03
-- title:
--   Examples41: fibre direct 41
-- statement:
--   **The complete direct fibre.**
--   `paperTunnellMapExec₄₁⁻¹(2,-1,1) = {(2,-1,2), (-4,-1,1)}`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L76-L83
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L76-L83

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000

theorem TunnellMap.Examples41.fibre_direct_41 (p : BRep 41) :
    paperTunnellMapExec pos41 squarefree41 t1 p = targetDirect41 ↔
      p = sourceDirect41a ∨ p = sourceDirect41b := by sorry
