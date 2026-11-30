-- Prove2me | Theorems.hex_76.hex_25.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_two_O
-- name    : PI.GoodTwo.AlgebraicValuationTrichotomy.two_O
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:05:09.189129+00:00
-- url     : https://prove2.me/theorems/7625d3fb-23b5-4796-96a6-3a4cf2a0efd5
-- title:
--   Algebraic Valuation Trichotomy: two O
-- statement:
--   The Algebraic Valuation Trichotomy construction uses the two O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L45-L47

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

theorem PI.GoodTwo.AlgebraicValuationTrichotomy.two_O : (2 : 𝓞 (Kq m)) = mkO m 2 0 := by sorry
