-- Prove2me | Theorems.hex_79.hex_d0.Thm_LateralTheory_E_ChartGeoPf_rangeKer_pf
-- name    : LateralTheory.E.ChartGeoPf.rangeKer_pf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:55:15.369459+00:00
-- url     : https://prove2.me/theorems/79d0c9bd-1472-5cd4-8d38-86155d72cf63
-- title:
--   Chart Geo Pf: range Ker pf
-- statement:
--   The Chart Geo Pf construction uses the range Ker pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartGeoPf.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartGeoPf.lean#L23-L37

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

theorem LateralTheory.E.ChartGeoPf.rangeKer_pf : RangeKer := by sorry
