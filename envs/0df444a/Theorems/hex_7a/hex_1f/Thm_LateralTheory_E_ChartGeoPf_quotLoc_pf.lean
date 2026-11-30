-- Prove2me | Theorems.hex_7a.hex_1f.Thm_LateralTheory_E_ChartGeoPf_quotLoc_pf
-- name    : LateralTheory.E.ChartGeoPf.quotLoc_pf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:55:10.639139+00:00
-- url     : https://prove2.me/theorems/7a1f1045-32f4-5ee9-85f5-d7ac82f3fa5e
-- title:
--   Chart Geo Pf: quot Loc pf
-- statement:
--   The Chart Geo Pf construction uses the quot Loc pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartGeoPf.lean#L39-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartGeoPf.lean#L39-L71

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

theorem LateralTheory.E.ChartGeoPf.quotLoc_pf : QuotLoc := by sorry
