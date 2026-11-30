-- Prove2me | Theorems.hex_af.hex_8b.Thm_PI_HwFix_UnitaryGroupMassFormula_sc_monomial
-- name    : PI.HwFix.UnitaryGroupMassFormula.sc_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:56:20.879479+00:00
-- url     : https://prove2.me/theorems/af8bca4d-a717-51ee-90e3-7390e400af66
-- title:
--   Unitary Group Mass Formula: sc monomial
-- statement:
--   The Unitary Group Mass Formula construction uses the sc monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/MonomialMemGe.lean#L144-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/MonomialMemGe.lean#L144-L156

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

theorem PI.HwFix.UnitaryGroupMassFormula.sc_monomial (w : σ → ℕ) (c : K) (m : σ →₀ ℕ) (a : K) :
    sc w c (monomial m a) = monomial m (c ^ Finsupp.weight w m * a) := by sorry
