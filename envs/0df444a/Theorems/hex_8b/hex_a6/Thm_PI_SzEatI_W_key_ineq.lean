-- Prove2me | Theorems.hex_8b.hex_a6.Thm_PI_SzEatI_W_key_ineq
-- name    : PI.SzEatI.W.key_ineq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:53:32.539915+00:00
-- url     : https://prove2.me/theorems/8ba6b5a9-d35f-56a0-bd24-6d7401c65ada
-- title:
--   W: key ineq
-- statement:
--   The W construction uses the key ineq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/ExpPowEq.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/ExpPowEq.lean#L9-L21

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

theorem PI.SzEatI.W.key_ineq (c0 E w : ℝ) (hE : 0 ≤ E) (hw : 1 + |c0| + 18 + 4 * E ≤ w) :
    c0 + 4 * (E * w) + 2 * w ^ 2 + 12 * w ≤ w ^ 6 := by sorry
