-- Prove2me | Theorems.hex_7e.hex_2d.Thm_TunnellMap_Examples41_tripleEqExec_iff
-- name    : TunnellMap.Examples41.tripleEqExec_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:14:52.994245+00:00
-- url     : https://prove2.me/theorems/7e2d947c-9632-5b45-9bc5-aaedc34c6dd8
-- title:
--   Examples41: triple Eq Exec iff
-- statement:
--   The Examples41 construction uses the triple Eq Exec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41CanonicalRerun.lean#L55-L59
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41CanonicalRerun.lean#L55-L59

import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
import Definitions.hex_ab.hex_42.Def_TunnellMap_InverseByRerun
import Definitions.hex_c9.hex_25.Def_TunnellMap_Examples41CanonicalRerun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.tripleEqExec_iff (u w : Triple) : tripleEqExec u w = true ↔ u = w := by sorry
