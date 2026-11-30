-- Prove2me | Theorems.hex_88.hex_71.Thm_P2M_PI_EntAtD_W_ExponentialCoefficients_prod_monomial__8baca9a8f2c3
-- name    : P2M_PI_EntAtD_W_ExponentialCoefficients_prod_monomial__8baca9a8f2c3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:39:54.795775+00:00
-- url     : https://prove2.me/theorems/8871c5b0-c360-558a-8c5f-d18b93b0939d
-- title:
--   P2 M PI Ent At D W Exponential Coefficients prod monomial  8baca9a8f2c3: P2 M PI Ent At D W Exponential Coefficients prod monomial  8baca9a8f2c3
-- statement:
--   The P2 M PI Ent At D W Exponential Coefficients prod monomial  8baca9a8f2c3 construction uses the P2 M PI Ent At D W Exponential Coefficients prod monomial  8baca9a8f2c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/ExpCoeff.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/ExpCoeff.lean#L58-L66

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

theorem P2M_PI_EntAtD_W_ExponentialCoefficients_prod_monomial__8baca9a8f2c3 {σ ι R : Type*} [CommSemiring R] (s : Finset ι) (f : ι → σ →₀ ℕ) (a : ι → R) :
    ∏ i ∈ s, MvPowerSeries.monomial (f i) (a i) =
      MvPowerSeries.monomial (∑ i ∈ s, f i) (∏ i ∈ s, a i) := by sorry

alias «PI».«EntAtD».«W».«ExponentialCoefficients».«prod_monomial'» := P2M_PI_EntAtD_W_ExponentialCoefficients_prod_monomial__8baca9a8f2c3
