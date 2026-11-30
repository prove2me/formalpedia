-- Prove2me | Theorems.hex_4d.hex_59.Thm_sandwich_of_chart
-- name    : sandwich_of_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T15:04:26.71792+00:00
-- url     : https://prove2.me/theorems/4d59b9e2-da57-4b1e-aaee-bd5021eb2d4f
-- title:
--   sandwich of chart: sandwich of chart
-- statement:
--   The sandwich of chart construction uses the sandwich of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/SwSandwichOf.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/SwSandwichOf.lean#L7-L10

import Definitions.hex_02.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_SandwichOfOfCharts
import Definitions.hex_e3.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_UnrealifyRL
import Definitions.hex_a7.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_ChartZeroEqOneOfLongWeylSq
import Definitions.hex_1d.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_SideAUnrealifyRL
import Definitions.hex_67.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_SideBUnrealifyRL
import Definitions.hex_03.hex_d3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SwSandwichOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem sandwich_of_chart : PI.SwSand.SandwichOf := by sorry
