-- Prove2me | Theorems.hex_70.hex_23.Thm_LateralTheory_E_ChartAcycPf_ChartAcyc_of
-- name    : LateralTheory.E.ChartAcycPf.ChartAcyc_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:04.340173+00:00
-- url     : https://prove2.me/theorems/7023c108-57cd-5db2-90de-b07396c4c4c8
-- title:
--   Chart Acyc Pf: Chart Acyc of
-- statement:
--   The Chart Acyc Pf construction uses the Chart Acyc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartAcycPf.lean#L45-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartAcycPf.lean#L45-L76

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_dd.hex_85.Def_Development_EtaleCohomology_EtaleSheaves_ChartAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.LineOneCut
open LateralTheory LateralTheory.E LateralTheory.E.ChartAcycPf

theorem LateralTheory.E.ChartAcycPf.ChartAcyc_of (hQ : QuotAcyc) : ChartAcyc := by sorry
