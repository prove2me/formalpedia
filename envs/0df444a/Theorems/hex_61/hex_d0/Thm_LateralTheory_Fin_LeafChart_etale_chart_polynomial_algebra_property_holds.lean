-- Prove2me | Theorems.hex_61.hex_d0.Thm_LateralTheory_Fin_LeafChart_etale_chart_polynomial_algebra_property_holds
-- name    : LateralTheory.Fin.LeafChart.etale_chart_polynomial_algebra_property_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:48.79314+00:00
-- url     : https://prove2.me/theorems/61d0f6f6-e4db-55f7-bc96-f98e9b02a2ef
-- title:
--   Leaf Chart: etale chart polynomial algebra property holds
-- statement:
--   The Leaf Chart construction uses the etale chart polynomial algebra property holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FinLeafChart.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FinLeafChart.lean#L30-L31

import Definitions.hex_30.hex_ae.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocPf
import Definitions.hex_fe.hex_3b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafShrinkPf
import Definitions.hex_77.hex_91.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRankPf
import Definitions.hex_14.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPickPf
import Definitions.hex_c7.hex_81.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSpanPf
import Definitions.hex_62.hex_1c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEtPf
import Definitions.hex_ca.hex_4d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCoordPf
import Definitions.hex_f9.hex_77.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSecPf
import Definitions.hex_f1.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPolyPf
import Definitions.hex_6e.hex_d4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbhdPf
import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_af.hex_03.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafChart

theorem LateralTheory.Fin.LeafChart.etale_chart_polynomial_algebra_property_holds : LateralTheory.CohomologicalPurity.ChartCut.LeafPoly := by sorry
