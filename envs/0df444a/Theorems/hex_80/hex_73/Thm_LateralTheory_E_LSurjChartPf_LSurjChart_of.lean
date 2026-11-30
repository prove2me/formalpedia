-- Prove2me | Theorems.hex_80.hex_73.Thm_LateralTheory_E_LSurjChartPf_LSurjChart_of
-- name    : LateralTheory.E.LSurjChartPf.LSurjChart_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:25:59.427321+00:00
-- url     : https://prove2.me/theorems/8073776d-f51b-5706-959f-9ad05d33f814
-- title:
--   LSurj Chart Pf: LSurj Chart of
-- statement:
--   The LSurj Chart Pf construction uses the LSurj Chart of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjectiveCharts.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjectiveCharts.lean#L44-L45

import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
import Mathlib
import Definitions.hex_55.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LSurjChartPf

theorem LateralTheory.E.LSurjChartPf.LSurjChart_of (hP : GraphPatch) (hB : FiniteChartSurj) : LateralTheory.E.LChartPf.LSurjChart := by sorry
