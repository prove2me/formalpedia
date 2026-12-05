-- Prove2me | Theorems.hex_7e.hex_98.Thm_PI_AprimeInfW_pushLFin_of_proper
-- name    : PI.AprimeInfW.pushLFin_of_proper
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:05:50.362925+00:00
-- url     : https://prove2.me/theorems/7e98fbe9-9f92-5b39-8a9b-5082f50f25a2
-- title:
--   Aprime Inf W: push LFin of proper
-- statement:
--   The Aprime Inf W construction uses the push LFin of proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ProperL.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ProperL.lean#L12-L19

import Mathlib
import Definitions.hex_21.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstY
import Definitions.hex_17.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct

theorem PI.AprimeInfW.pushLFin_of_proper (h : ProperOrb) : PushLFin := by sorry
