-- Prove2me | Theorems.hex_8e.hex_c0.Thm_TunnellMap_Examples41_tunnellMapTotal41_fibre_direct_set
-- name    : TunnellMap.Examples41.tunnellMapTotal41_fibre_direct_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:47:13.947135+00:00
-- url     : https://prove2.me/theorems/8ec09ef2-e706-5e5e-b0b0-c3fa658b2af2
-- title:
--   Examples41: tunnell Map Total41 fibre direct set
-- statement:
--   The direct fibre of the public map, as a literal set equality.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L66-L71
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L66-L71

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA

theorem TunnellMap.Examples41.tunnellMapTotal41_fibre_direct_set :
    {p : BRep 41 | tunnellMapTotal41 p = targetDirect41} =
      {sourceDirect41a, sourceDirect41b} := by sorry
