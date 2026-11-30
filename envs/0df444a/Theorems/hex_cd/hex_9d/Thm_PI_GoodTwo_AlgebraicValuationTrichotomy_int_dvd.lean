-- Prove2me | Theorems.hex_cd.hex_9d.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_int_dvd
-- name    : PI.GoodTwo.AlgebraicValuationTrichotomy.int_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:21:25.568877+00:00
-- url     : https://prove2.me/theorems/cd9dbad5-32d7-5846-ad7e-c0ef7cd02a1e
-- title:
--   Algebraic Valuation Trichotomy: int dvd
-- statement:
--   The Algebraic Valuation Trichotomy construction uses the int dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L68-L74

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]

theorem PI.GoodTwo.AlgebraicValuationTrichotomy.int_dvd (d : ℕ) (hd : Squarefree d) (hdm : d + 1 = 4 * m) {a b : ℤ}
    (h : mkO m a 0 ∣ mkO m b 0) : a ∣ b := by sorry
