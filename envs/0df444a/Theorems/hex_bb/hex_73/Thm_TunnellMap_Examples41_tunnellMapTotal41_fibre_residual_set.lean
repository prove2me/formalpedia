-- Prove2me | Theorems.hex_bb.hex_73.Thm_TunnellMap_Examples41_tunnellMapTotal41_fibre_residual_set
-- name    : TunnellMap.Examples41.tunnellMapTotal41_fibre_residual_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:47:52.941132+00:00
-- url     : https://prove2.me/theorems/bb73e547-9abb-5f09-a6ba-79bab1050e4b
-- title:
--   Examples41: tunnell Map Total41 fibre residual set
-- statement:
--   The residual fibre of the public map, as a literal set equality.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L74-L79
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L74-L79

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA

theorem TunnellMap.Examples41.tunnellMapTotal41_fibre_residual_set :
    {p : BRep 41 | tunnellMapTotal41 p = targetResidual41} =
      {sourceResidual41a, sourceResidual41b} := by sorry
