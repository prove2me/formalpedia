-- Prove2me | Theorems.hex_98.hex_8d.Thm_PI_UnitaryGroupMassFormula_QmMove_Mv_last
-- name    : PI.UnitaryGroupMassFormula.QmMove.Mv_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:40:44.046492+00:00
-- url     : https://prove2.me/theorems/988d28bc-a72b-5d45-962c-956a4c618a35
-- title:
--   Qm Move: Mv last
-- statement:
--   The Qm Move construction uses the Mv last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovariantVectorMove/SumPermsSignSquared.lean#L162-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovariantVectorMove/SumPermsSignSquared.lean#L162-L175

import Definitions.hex_f1.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovariantVectorMove_MoveOperatorCovariance
import Definitions.hex_31.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovariantVectorMove_SumPermsSignSquared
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
variable {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} (E : Fin n → Fin n → A) (y : Fin n → A)
  (a : Fin m → Fin n) (b : Fin (m + 1) → Fin n) (w : ℂ)

theorem PI.UnitaryGroupMassFormula.QmMove.Mv_last (hE : GlRel E) : Mv E y a b w m = (m.factorial : A) * ∑ j : Fin (m + 1),
    (((-1 : ℤ) ^ (m - (j : ℕ)) : ℤ) : A) * (qminor E a (b ∘ j.succAbove) (w - 1) * y (b j)) := by sorry
