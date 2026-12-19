-- Prove2me | Theorems.hex_6d.hex_fd.Thm_GlobalTheory_SiegJoin_chartSt5_holds
-- name    : GlobalTheory.SiegJoin.chartSt5_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T05:45:52.784001+00:00
-- url     : https://prove2.me/theorems/6dfd5394-516e-53ab-ad20-d26b64309de6
-- title:
--   Sieg Join: chart St5 holds
-- statement:
--   The Sieg Join construction uses the chart St5 holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinimalBlowupSmoothWithSemiAbelianCharts.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinimalBlowupSmoothWithSemiAbelianCharts.lean#L9-L12

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_a5.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionBlowupStatement
import Definitions.hex_b5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChartSiegelNormalizedBlowupStatement
import Definitions.hex_e1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinimalBlowupSmoothWithSemiAbelianCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SiegJoin

theorem GlobalTheory.SiegJoin.chartSt5_holds : ChartSt5 := by sorry
