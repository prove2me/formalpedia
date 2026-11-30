-- Prove2me | Theorems.hex_53.hex_4d.Thm_PI_BeConjNormW_InverseCommuting_coeff_pow_int
-- name    : PI.BeConjNormW.InverseCommuting.coeff_pow_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:24:23.324478+00:00
-- url     : https://prove2.me/theorems/534db809-d6f2-5c85-a4e7-d55135e2b1b7
-- title:
--   Inverse Commuting: coeff pow int
-- statement:
--   The Inverse Commuting construction uses the coeff pow int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ConjugateNormBound/MemIntegerRingIffNormLeOne.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ConjugateNormBound/MemIntegerRingIffNormLeOne.lean#L20-L32

import Mathlib
import Definitions.hex_39.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_Development
import Definitions.hex_12.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_MemIntegerRingIffNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical PowerSeries
open PI PI.BeConjNormW
open PI.BeConjNormW.InverseCommuting
variable {p : ℕ} [Fact p.Prime]

theorem PI.BeConjNormW.InverseCommuting.coeff_pow_int {f : PowerSeries ℂ_[p]} (hf : ∀ n, ‖coeff n f‖ ≤ 1) (k n : ℕ) :
    ‖coeff n (f ^ k)‖ ≤ 1 := by sorry
