-- Prove2me | Theorems.hex_62.hex_7c.Thm_Formalism_L2_S_Pv_Chart_chartC_holds
-- name    : Formalism.L2.S.Pv.Chart.chartC_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:47:40.038643+00:00
-- url     : https://prove2.me/theorems/627c2e9f-2040-5edb-9ae0-2f374ea79d37
-- title:
--   Chart: chart C holds
-- statement:
--   The Chart construction uses the chart C holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/ChartCG.lean#L33-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/ChartCG.lean#L33-L85

import Definitions.hex_5d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartC
import Definitions.hex_5c.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartCG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
open MeasureTheory Finset NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.L2.SG.LocWSOf
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Chart
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.S.Pv.Chart.chartC_holds : Formalism.L2.SG.NGCut.StabilizerCovolume.ChartC := by sorry
