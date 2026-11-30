-- Prove2me | Theorems.hex_bf.hex_9d.Thm_PI_EntAtD_W_ExponentialCoefficients_coeff_pow
-- name    : PI.EntAtD.W.ExponentialCoefficients.coeff_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:29.943003+00:00
-- url     : https://prove2.me/theorems/bf9d9674-0020-590d-8bb1-9bac4f166a25
-- title:
--   Exponential Coefficients: coeff pow
-- statement:
--   The Exponential Coefficients construction uses the coeff pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/ExpCoeff.lean#L102-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/ExpCoeff.lean#L102-L144

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_0f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_ExpCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
open PI.EntAtD.W.ExponentialCoefficients
variable {H : Type} [Fintype H] [DecidableEq H] {N0 N1 : ℕ}
variable (p : ℕ) [Fact p.Prime]

theorem PI.EntAtD.W.ExponentialCoefficients.coeff_pow (S : ℂ_[p]) (ut : H → ℂ_[p]) (κ : ZV H N0 N1 →₀ ℕ) (d : ℕ) :
    MvPowerSeries.coeff κ ((∑ j : JI H N0 N1, MvPowerSeries.monomial (eJ j) (-(S * ut j.1))) ^ d) =
      if (∀ t a b, κ ((false, t), a, b) = κ ((true, t), a, b)) ∧ ∑ j, κ (vX true j) = d then
        ((Nat.multinomial Finset.univ fun j => κ (vX true j) : ℕ) : ℂ_[p]) *
          ∏ j, (-(S * ut j.1)) ^ κ (vX true j)
      else 0 := by sorry
