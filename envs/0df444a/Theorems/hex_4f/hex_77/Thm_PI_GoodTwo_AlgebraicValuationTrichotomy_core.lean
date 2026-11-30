-- Prove2me | Theorems.hex_4f.hex_77.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_core
-- name    : PI.GoodTwo.AlgebraicValuationTrichotomy.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:26:13.195644+00:00
-- url     : https://prove2.me/theorems/4f77eca0-d72e-4671-9f28-32daf51f8e08
-- title:
--   Algebraic Valuation Trichotomy: core
-- statement:
--   The Algebraic Valuation Trichotomy construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/ExistsNormEqTwoPow.lean#L10-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/ExistsNormEqTwoPow.lean#L10-L117

import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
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
open scoped nonZeroDivisors

theorem PI.GoodTwo.AlgebraicValuationTrichotomy.core (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)] (d : ℕ) (hd : Squarefree d)
    (hdm : d + 1 = 4 * m) (hme : Even m) :
    ∃ (h : ℕ) (x y : ℤ), 0 < h ∧ Odd y ∧ x ^ 2 + x * y + (m : ℤ) * y ^ 2 = 2 ^ h := by sorry
