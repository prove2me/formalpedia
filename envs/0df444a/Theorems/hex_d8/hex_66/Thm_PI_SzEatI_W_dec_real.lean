-- Prove2me | Theorems.hex_d8.hex_66.Thm_PI_SzEatI_W_dec_real
-- name    : PI.SzEatI.W.dec_real
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:39.445227+00:00
-- url     : https://prove2.me/theorems/d86683fa-a5c6-5668-b43e-4bfe55bc29af
-- title:
--   W: dec real
-- statement:
--   The W construction uses the dec real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L149-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L149-L155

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

theorem PI.SzEatI.W.dec_real (lp M gm T B c6 s p C N1 N2 lY d1 Nm l d2 : ℝ) (hlp : lp ≠ 0) :
    lp * (M + gm * T * B + c6 * s / p + C * N1 * N2 * (lY / lp + 1) +
        (d1 * C * Nm ^ 2 * (l / lp) + d2 * T * (l / lp) ^ 2) - M) =
      lp * (gm * T * B) + lp * (c6 * s / p) + C * N1 * N2 * (lY + lp) +
        (d1 * C * Nm ^ 2 * l + d2 * T * l ^ 2 / lp) := by sorry
