-- Prove2me | Theorems.hex_68.hex_2e.Thm_PI_SzEatI_W_exp_pow_eq
-- name    : PI.SzEatI.W.exp_pow_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:09.576352+00:00
-- url     : https://prove2.me/theorems/682ebc3f-25ab-5124-83d7-ed096ca42bf0
-- title:
--   W: exp pow eq
-- statement:
--   The W construction uses the exp pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/ExpPowEq.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/ExpPowEq.lean#L23-L23

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_7b.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_ExpPowEq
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

theorem PI.SzEatI.W.exp_pow_eq (y : ℝ) (k : ℕ) : Real.exp y ^ k = Real.exp (k * y) := by sorry
