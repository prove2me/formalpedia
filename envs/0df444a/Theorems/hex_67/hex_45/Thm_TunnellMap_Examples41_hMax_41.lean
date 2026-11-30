-- Prove2me | Theorems.hex_67.hex_45.Thm_TunnellMap_Examples41_hMax_41
-- name    : TunnellMap.Examples41.hMax_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:57:00.241266+00:00
-- url     : https://prove2.me/theorems/6745819b-5b4e-5c7f-9b3c-1a0fd8340c19
-- title:
--   Examples41: h Max 41
-- statement:
--   The outer loop of the generator for `n = 41` runs over `h = 1, …, 20`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L150-L150
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L150-L150

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.hMax_41 : hMax 41 = 20 := by sorry
