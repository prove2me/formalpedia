-- Prove2me | Theorems.hex_ce.hex_a3.Thm_PI_SzEatI_W_gam_le
-- name    : PI.SzEatI.W.gam_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:51:55.50506+00:00
-- url     : https://prove2.me/theorems/cea3db57-4856-4c52-8906-0eb634669f5d
-- title:
--   W: gam le
-- statement:
--   The W construction uses the gam le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L63-L69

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

theorem PI.SzEatI.W.gam_le (p : ℕ) (hp : 2 ≤ p) : gam p ≤ 2 / (p : ℝ) := by sorry
