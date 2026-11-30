-- Prove2me | Theorems.hex_9c.hex_65.Thm_PI_FRS_le_Xa_of_same
-- name    : PI.FRS.le_Xa_of_same
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:11:19.660871+00:00
-- url     : https://prove2.me/theorems/9c65b888-1bec-5ff7-9e82-a6afcd2a6d78
-- title:
--   FRS: le Xa of same
-- statement:
--   The FRS construction uses the le Xa of same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CNeZeroOfSame.lean#L91-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CNeZeroOfSame.lean#L91-L127

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem PI.FRS.le_Xa_of_same (F : FlagG S r T) (F' : FlagG S r T') (c : Fin (r + 1) → E)
    (hs : SameFlag F F' c) :
    ∀ a : ℕ, a ≤ r → F.Xa a ≤ F'.Xa a ∧ ∀ k : Fin r, k.val < a → c k.castSucc ≠ 0
  := by sorry
