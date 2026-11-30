-- Prove2me | Theorems.hex_4d.hex_4c.Thm_GlobalTheory_GaugeKExists_gaugeK
-- name    : GlobalTheory.GaugeKExists.gaugeK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:58.872166+00:00
-- url     : https://prove2.me/theorems/4d4c3dc1-8184-56c6-94aa-3a44c2b63448
-- title:
--   Gauge KExists: gauge K
-- statement:
--   The Gauge KExists construction uses the gauge K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabiliserUnitaryGroupHasGaugeMeasure.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabiliserUnitaryGroupHasGaugeMeasure.lean#L9-L11

import Mathlib
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_7c.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVolMt
import Definitions.hex_1c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserUnitaryGroupHasGaugeMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeKExists

theorem GlobalTheory.GaugeKExists.gaugeK : PI.RhsWLim.W.GaugeK := by sorry
