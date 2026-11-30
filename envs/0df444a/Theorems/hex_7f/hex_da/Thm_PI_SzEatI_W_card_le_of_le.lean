-- Prove2me | Theorems.hex_7f.hex_da.Thm_PI_SzEatI_W_card_le_of_le
-- name    : PI.SzEatI.W.card_le_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:30:56.698767+00:00
-- url     : https://prove2.me/theorems/7fdaf255-5ab0-4d89-9623-ba1069a016e7
-- title:
--   W: card le of le
-- statement:
--   The W construction uses the card le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/Development.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/Development.lean#L33-L43

import Definitions.hex_8a.hex_47.Def_Formalism_PeriodIntegrals_SzEatI
import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G

theorem PI.SzEatI.W.card_le_of_le (S : Finset ℕ) (Y : ℝ) (hY : 0 ≤ Y) (h : ∀ p ∈ S, 1 ≤ p ∧ (p : ℝ) ≤ Y) :
    (S.card : ℝ) ≤ Y := by sorry
