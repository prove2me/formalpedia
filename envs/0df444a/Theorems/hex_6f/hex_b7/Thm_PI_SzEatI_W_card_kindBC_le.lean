-- Prove2me | Theorems.hex_6f.hex_b7.Thm_PI_SzEatI_W_card_kindBC_le
-- name    : PI.SzEatI.W.card_kindBC_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:31:03.029152+00:00
-- url     : https://prove2.me/theorems/6fb7f9cf-c00c-4068-b334-7c2c92a81cae
-- title:
--   W: card kind BC le
-- statement:
--   The W construction uses the card kind BC le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L21-L25

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound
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
variable {D : D7}

theorem PI.SzEatI.W.card_kindBC_le (p : ℕ) : ((kindBC D p).card : ℝ) ≤ (D.R.f : ℝ) := by sorry
