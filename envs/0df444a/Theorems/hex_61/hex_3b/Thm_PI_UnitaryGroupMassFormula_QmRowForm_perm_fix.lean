-- Prove2me | Theorems.hex_61.hex_3b.Thm_PI_UnitaryGroupMassFormula_QmRowForm_perm_fix
-- name    : PI.UnitaryGroupMassFormula.QmRowForm.perm_fix
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:46:18.823796+00:00
-- url     : https://prove2.me/theorems/613b9c52-3859-4be2-8e85-622669fe7b3f
-- title:
--   Qm Row Form: perm fix
-- statement:
--   The Qm Row Form construction uses the perm fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RowFormPermutationSplit/PermutedRowProductSplit.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RowFormPermutationSplit/PermutedRowProductSplit.lean#L41-L51

import Definitions.hex_7e.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_Development
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_27.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowFormPermutationSplit_PermutedRowProductSplit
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmRowForm

theorem PI.UnitaryGroupMassFormula.QmRowForm.perm_fix {m : ℕ} (i : Fin m) (k : Fin (m + 1)) (h1 : (k : ℕ) ≠ i) (h2 : (k : ℕ) ≠ (i : ℕ) + 1) :
    Equiv.swap i.castSucc i.succ k = k := by sorry
