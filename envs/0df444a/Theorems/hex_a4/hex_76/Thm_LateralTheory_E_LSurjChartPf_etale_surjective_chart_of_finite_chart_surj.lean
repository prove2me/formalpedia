-- Prove2me | Theorems.hex_a4.hex_76.Thm_LateralTheory_E_LSurjChartPf_etale_surjective_chart_of_finite_chart_surj
-- name    : LateralTheory.E.LSurjChartPf.etale_surjective_chart_of_finite_chart_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:34.039711+00:00
-- url     : https://prove2.me/theorems/a4762920-1cbc-5308-b8b9-bedee7307d04
-- title:
--   LSurj Chart Pf: etale surjective chart of finite chart surj
-- statement:
--   The LSurj Chart Pf construction uses the etale surjective chart of finite chart surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjectiveCharts/EtaleSurjectiveChartOfFiniteChartSurj.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjectiveCharts/EtaleSurjectiveChartOfFiniteChartSurj.lean#L95-L96

import Definitions.hex_55.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts
import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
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

theorem LateralTheory.E.LSurjChartPf.etale_surjective_chart_of_finite_chart_surj (hB : FiniteChartSurj) : LateralTheory.E.LChartPf.LSurjChart := by sorry
