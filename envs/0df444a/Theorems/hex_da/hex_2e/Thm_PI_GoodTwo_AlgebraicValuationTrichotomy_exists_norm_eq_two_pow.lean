-- Prove2me | Theorems.hex_da.hex_2e.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_exists_norm_eq_two_pow
-- name    : PI.GoodTwo.AlgebraicValuationTrichotomy.exists_norm_eq_two_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:26:44.612312+00:00
-- url     : https://prove2.me/theorems/da2e1a80-fe23-4bb1-b25e-9566e267494f
-- title:
--   Algebraic Valuation Trichotomy: exists norm eq two pow
-- statement:
--   The Algebraic Valuation Trichotomy construction uses the exists norm eq two pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/ExistsNormEqTwoPow.lean#L119-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/ExistsNormEqTwoPow.lean#L119-L125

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

theorem PI.GoodTwo.AlgebraicValuationTrichotomy.exists_norm_eq_two_pow (d : ℕ) (hd : Squarefree d) (h7 : d % 8 = 7) :
    ∃ (h : ℕ) (x y : ℤ), 0 < h ∧ Odd y ∧
      x ^ 2 + x * y + (((d + 1) / 4 : ℕ) : ℤ) * y ^ 2 = 2 ^ h := by sorry
