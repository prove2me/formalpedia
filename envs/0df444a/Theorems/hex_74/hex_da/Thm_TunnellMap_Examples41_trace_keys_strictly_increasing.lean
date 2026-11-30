-- Prove2me | Theorems.hex_74.hex_da.Thm_TunnellMap_Examples41_trace_keys_strictly_increasing
-- name    : TunnellMap.Examples41.trace_keys_strictly_increasing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:08:45.105136+00:00
-- url     : https://prove2.me/theorems/74da53f6-fc24-5134-89a9-d77f001912a0
-- title:
--   Examples41: trace keys strictly increasing
-- statement:
--   The four keys of the executed trace are strictly increasing.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L264-L269
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L264-L269

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.trace_keys_strictly_increasing :
    genRecord1.key < genRecord2.key ∧ genRecord2.key < genRecord3.key ∧
      genRecord3.key < genRecord4.key := by sorry
