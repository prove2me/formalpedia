-- Prove2me | Theorems.hex_bd.hex_22.Thm_MassDataLevelSSteps_haarIdxGlob_holds
-- name    : MassDataLevelSSteps.haarIdxGlob_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:55:13.49345+00:00
-- url     : https://prove2.me/theorems/bd22363b-e3e7-5774-9b70-9c0e128cf4b7
-- title:
--   Mass Data Level SSteps: haar Idx Glob holds
-- statement:
--   The Mass Data Level SSteps construction uses the haar Idx Glob holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/EvalVOpen.lean#L299-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/EvalVOpen.lean#L299-L300

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
open scoped TensorProduct

theorem MassDataLevelSSteps.haarIdxGlob_holds : HaarIdxGlob := by sorry
