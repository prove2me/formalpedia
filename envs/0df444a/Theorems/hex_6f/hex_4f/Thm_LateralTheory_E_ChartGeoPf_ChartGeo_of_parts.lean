-- Prove2me | Theorems.hex_6f.hex_4f.Thm_LateralTheory_E_ChartGeoPf_ChartGeo_of_parts
-- name    : LateralTheory.E.ChartGeoPf.ChartGeo_of_parts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:55:07.66415+00:00
-- url     : https://prove2.me/theorems/6f4f609b-3f56-50ae-9f2d-8d106087c615
-- title:
--   Chart Geo Pf: Chart Geo of parts
-- statement:
--   The Chart Geo Pf construction uses the Chart Geo of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartGeoPf.lean#L73-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartGeoPf.lean#L73-L85

import Definitions.hex_d5.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_ChartGeoGlue
import Definitions.hex_65.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_ChartGeoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.ChartGeoPf

theorem LateralTheory.E.ChartGeoPf.ChartGeo_of_parts (h1 : ChartStdGeo) (h2 : RangeKer) (h3 : QuotLoc) : LateralTheory.E.LeafChartAffPf.ChartGeo := by sorry
