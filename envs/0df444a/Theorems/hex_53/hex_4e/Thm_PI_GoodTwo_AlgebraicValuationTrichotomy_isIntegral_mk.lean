-- Prove2me | Theorems.hex_53.hex_4e.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_isIntegral_mk
-- name    : PI.GoodTwo.AlgebraicValuationTrichotomy.isIntegral_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:41:31.719913+00:00
-- url     : https://prove2.me/theorems/534eb383-c474-5f4f-aaa5-6d16dcacb9b8
-- title:
--   Algebraic Valuation Trichotomy: is Integral mk
-- statement:
--   The Algebraic Valuation Trichotomy construction uses the is Integral mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/RatIntOfIntegral.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/RatIntOfIntegral.lean#L48-L52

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

theorem PI.GoodTwo.AlgebraicValuationTrichotomy.isIntegral_mk (x y : ℤ) : IsIntegral ℤ (⟨x, y⟩ : Kq m) := by sorry
