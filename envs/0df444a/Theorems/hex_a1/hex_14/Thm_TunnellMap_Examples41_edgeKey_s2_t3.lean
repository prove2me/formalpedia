-- Prove2me | Theorems.hex_a1.hex_14.Thm_TunnellMap_Examples41_edgeKey_s2_t3
-- name    : TunnellMap.Examples41.edgeKey_s2_t3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:25:46.205818+00:00
-- url     : https://prove2.me/theorems/a114b4e6-498f-44ed-970e-cad21903c825
-- title:
--   Examples41: edge Key s2 t3
-- statement:
--   The Examples41 construction uses the edge Key s2 t3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41Residual.lean#L309-L316
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41Residual.lean#L309-L316

import Definitions.hex_99.hex_58.Def_TunnellMap_Examples41
import Definitions.hex_bc.hex_39.Def_TunnellMap_Examples41Residual
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 10000

theorem TunnellMap.Examples41.edgeKey_s2_t3 : representativeEdgeKey s2 t3 = key41 20 1 4 1 := by sorry
