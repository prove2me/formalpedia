-- Prove2me | Theorems.hex_d4.hex_7f.Thm_PI_HwFix_UnitaryGroupMassFormula_coeff_sc
-- name    : PI.HwFix.UnitaryGroupMassFormula.coeff_sc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:00:03.424707+00:00
-- url     : https://prove2.me/theorems/d47fd097-3ff0-4805-85b2-20d835257d91
-- title:
--   Unitary Group Mass Formula: coeff sc
-- statement:
--   The Unitary Group Mass Formula construction uses the coeff sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/MonomialMemGe.lean#L158-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/MonomialMemGe.lean#L158-L167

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

theorem PI.HwFix.UnitaryGroupMassFormula.coeff_sc (w : σ → ℕ) (c : K) (F : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (sc w c F) = c ^ Finsupp.weight w m * coeff m F := by sorry
