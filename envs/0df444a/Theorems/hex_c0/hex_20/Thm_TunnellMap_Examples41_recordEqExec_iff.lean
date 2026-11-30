-- Prove2me | Theorems.hex_c0.hex_20.Thm_TunnellMap_Examples41_recordEqExec_iff
-- name    : TunnellMap.Examples41.recordEqExec_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:59:33.230459+00:00
-- url     : https://prove2.me/theorems/c020c50f-40d4-4e4b-acd8-955e4f04c84e
-- title:
--   Examples41: record Eq Exec iff
-- statement:
--   The Examples41 construction uses the record Eq Exec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L67-L71
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L67-L71

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.recordEqExec_iff (a b : IncidentRecord) : recordEqExec a b = true ↔ a = b := by sorry
