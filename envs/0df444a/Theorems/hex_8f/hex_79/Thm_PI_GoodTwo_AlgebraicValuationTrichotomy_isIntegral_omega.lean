-- Prove2me | Theorems.hex_8f.hex_79.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_isIntegral_omega
-- name    : PI.GoodTwo.AlgebraicValuationTrichotomy.isIntegral_omega
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:41:33.757775+00:00
-- url     : https://prove2.me/theorems/8f790c13-5990-5d31-a8fa-d75023c91fd0
-- title:
--   Algebraic Valuation Trichotomy: is Integral omega
-- statement:
--   The Algebraic Valuation Trichotomy construction uses the is Integral omega property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/RatIntOfIntegral.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/RatIntOfIntegral.lean#L43-L46

import Mathlib
import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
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

theorem PI.GoodTwo.AlgebraicValuationTrichotomy.isIntegral_omega : IsIntegral ℤ (ω : Kq m) := by sorry
