-- Prove2me | Theorems.hex_6d.hex_01.Thm_PI_AprimeInfW_ainfValue_of
-- name    : PI.AprimeInfW.ainfValue_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:47:04.751188+00:00
-- url     : https://prove2.me/theorems/6d018467-6e8c-5736-bd45-5380ed978715
-- title:
--   Aprime Inf W: ainf Value of
-- statement:
--   The Aprime Inf W construction uses the ainf Value of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/AinfValueOf.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/AinfValueOf.lean#L66-L75

import Mathlib
import Definitions.hex_7a.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ClauseUnique
import Definitions.hex_8a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AinfValueOf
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
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct

theorem PI.AprimeInfW.ainfValue_of (hE : ExInf) (hP : PushInf) (hW : WeilInf) (hH : HtotInf) : AinfValue := by sorry
