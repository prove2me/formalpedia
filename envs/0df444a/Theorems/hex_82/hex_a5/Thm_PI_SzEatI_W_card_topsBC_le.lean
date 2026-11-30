-- Prove2me | Theorems.hex_82.hex_a5.Thm_PI_SzEatI_W_card_topsBC_le
-- name    : PI.SzEatI.W.card_topsBC_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:10.229977+00:00
-- url     : https://prove2.me/theorems/82a559b1-ff40-54b4-b4a3-ed60ea8c9ccc
-- title:
--   W: card tops BC le
-- statement:
--   The W construction uses the card tops BC le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L27-L34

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

theorem PI.SzEatI.W.card_topsBC_le (p : ℕ) : ((topsBC D p).card : ℝ) ≤ (D.R.f : ℝ) := by sorry
