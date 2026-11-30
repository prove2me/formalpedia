-- Prove2me | Theorems.hex_99.hex_63.Thm_PI_UnitaryGroupMassFormula_QmMove_firstColumnSplit_succ
-- name    : PI.UnitaryGroupMassFormula.QmMove.firstColumnSplit_succ
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:46:33.004788+00:00
-- url     : https://prove2.me/theorems/99633925-f977-429b-ba82-d036ea33a025
-- title:
--   Qm Move: first Column Split succ
-- statement:
--   The Qm Move construction uses the first Column Split succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovariantVectorMove/SumPermEqSumFirstColumnSplit.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovariantVectorMove/SumPermEqSumFirstColumnSplit.lean#L63-L65

import Definitions.hex_62.hex_cd.Def_Formalism_PeriodIntegrals_QmDefs
import Definitions.hex_15.hex_3a.Def_Formalism_PeriodIntegrals_QmMove
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_c4.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovariantVectorMove_SumPermEqSumFirstColumnSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmMove

theorem PI.UnitaryGroupMassFormula.QmMove.firstColumnSplit_succ (m : ℕ) (j : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) (k : Fin m) :
    phi0 m (j, ρ) k.succ = j.succAbove (ρ k) := by sorry
