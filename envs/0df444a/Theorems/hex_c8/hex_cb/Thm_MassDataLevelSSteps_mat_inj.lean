-- Prove2me | Theorems.hex_c8.hex_cb.Thm_MassDataLevelSSteps_mat_inj
-- name    : MassDataLevelSSteps.mat_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:53:48.257884+00:00
-- url     : https://prove2.me/theorems/c8cba79c-eb45-5be6-a993-036bd6b6d5ba
-- title:
--   Mass Data Level SSteps: mat inj
-- statement:
--   The Mass Data Level SSteps construction uses the mat inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/GlobProdOfK2Loc.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/GlobProdOfK2Loc.lean#L60-L65

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_14.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_TensInjHolds
import Definitions.hex_fd.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_EventuallyStruct
import Definitions.hex_45.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_GlobProdOfK2Loc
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D)

theorem MassDataLevelSSteps.mat_inj (M N : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Af X.B.I.F ⊗[X.B.I.F] X.B.I.E))
    (h : ∀ v, M.map (tensMap (E := X.B.I.E) (evalV X.B.I.F v)) = N.map (tensMap (E := X.B.I.E) (evalV X.B.I.F v))) :
    M = N := by sorry
