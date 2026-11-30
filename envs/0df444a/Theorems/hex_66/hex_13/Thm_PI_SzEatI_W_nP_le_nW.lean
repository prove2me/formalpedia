-- Prove2me | Theorems.hex_66.hex_13.Thm_PI_SzEatI_W_nP_le_nW
-- name    : PI.SzEatI.W.nP_le_nW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:56:58.240143+00:00
-- url     : https://prove2.me/theorems/6613b364-2438-4649-92d7-2a4a39d0915e
-- title:
--   W: n P le n W
-- statement:
--   The W construction uses the n P le n W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L51-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L51-L61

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

theorem PI.SzEatI.W.nP_le_nW (p : ℕ) : (nP D p : ℝ) ≤ 2 * (D.R.n : ℝ) := by sorry
