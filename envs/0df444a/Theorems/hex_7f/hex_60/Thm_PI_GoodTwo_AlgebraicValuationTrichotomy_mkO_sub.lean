-- Prove2me | Theorems.hex_7f.hex_60.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_mkO_sub
-- name    : PI.GoodTwo.AlgebraicValuationTrichotomy.mkO_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:43.176132+00:00
-- url     : https://prove2.me/theorems/7f6071ff-9643-4349-b3cc-b586dd6f1b56
-- title:
--   Algebraic Valuation Trichotomy: mk O sub
-- statement:
--   The Algebraic Valuation Trichotomy construction uses the mk O sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L35-L38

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

theorem PI.GoodTwo.AlgebraicValuationTrichotomy.mkO_sub (a b c e : ℤ) : mkO m a b - mkO m c e = mkO m (a - c) (b - e) := by sorry
