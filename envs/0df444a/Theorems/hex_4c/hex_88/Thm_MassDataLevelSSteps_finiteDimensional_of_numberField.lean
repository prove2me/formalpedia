-- Prove2me | Theorems.hex_4c.hex_88.Thm_MassDataLevelSSteps_finiteDimensional_of_numberField
-- name    : MassDataLevelSSteps.finiteDimensional_of_numberField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:03:53.033552+00:00
-- url     : https://prove2.me/theorems/4c8865e2-adae-48c4-a8fd-391f425f2e10
-- title:
--   Mass Data Level SSteps: finite Dimensional of number Field
-- statement:
--   The Mass Data Level SSteps construction uses the finite Dimensional of number Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/KSpTop.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/KSpTop.lean#L12-L14

import Mathlib
import Definitions.hex_9d.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_TypedNeOf
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Definitions.hex_50.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_KSpTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge

theorem MassDataLevelSSteps.finiteDimensional_of_numberField (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : FiniteDimensional F E := by sorry
