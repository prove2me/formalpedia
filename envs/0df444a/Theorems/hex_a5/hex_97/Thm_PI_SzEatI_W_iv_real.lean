-- Prove2me | Theorems.hex_a5.hex_97.Thm_PI_SzEatI_W_iv_real
-- name    : PI.SzEatI.W.iv_real
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:50:10.87717+00:00
-- url     : https://prove2.me/theorems/a597eee7-e7ca-572a-9a0c-e561d2748870
-- title:
--   W: iv real
-- statement:
--   The W construction uses the iv real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L157-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L157-L186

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

theorem PI.SzEatI.W.iv_real (d1 d2 C T f Nm l lp : ℝ) (hC : C ≤ f) (hT : T ≤ f) (hC0 : 0 ≤ C) (hT0 : 0 ≤ T)
    (hl : 0 ≤ l) (hlp : 1 / 2 ≤ lp) :
    d1 * C * Nm ^ 2 * l + d2 * T * l ^ 2 / lp ≤ f * (|d1| * Nm ^ 2 * l + 2 * |d2| * l ^ 2) := by sorry
