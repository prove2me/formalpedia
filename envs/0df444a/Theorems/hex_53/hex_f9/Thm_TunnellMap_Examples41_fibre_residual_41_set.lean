-- Prove2me | Theorems.hex_53.hex_f9.Thm_TunnellMap_Examples41_fibre_residual_41_set
-- name    : TunnellMap.Examples41.fibre_residual_41_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:46:01.306921+00:00
-- url     : https://prove2.me/theorems/53f9c028-08a5-5375-9621-10e62f95f376
-- title:
--   Examples41: fibre residual 41 set
-- statement:
--   The residual fibre as a literal set equality.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L104-L108
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L104-L108

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000

theorem TunnellMap.Examples41.fibre_residual_41_set :
    {p : BRep 41 | paperTunnellMapExec pos41 squarefree41 t1 p = targetResidual41} =
      {sourceResidual41a, sourceResidual41b} := by sorry
