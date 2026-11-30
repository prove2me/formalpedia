-- Prove2me | Theorems.hex_ba.hex_e6.Thm_PI_HwFix_UnitaryGroupMassFormula_monomial_mem_Ge
-- name    : PI.HwFix.UnitaryGroupMassFormula.monomial_mem_Ge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:05:40.76027+00:00
-- url     : https://prove2.me/theorems/bae673c3-7b49-4df2-887a-b4bc44fe85f1
-- title:
--   Unitary Group Mass Formula: monomial mem Ge
-- statement:
--   The Unitary Group Mass Formula construction uses the monomial mem Ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/MonomialMemGe.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/MonomialMemGe.lean#L47-L53

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]

theorem PI.HwFix.UnitaryGroupMassFormula.monomial_mem_Ge (w : σ → ℕ) (m : σ →₀ ℕ) (c : K) : monomial m c ∈ Ge w (Finsupp.weight w m) := by sorry
