-- Prove2me | Theorems.hex_b2.hex_03.Thm_PI_HwFix_UnitaryGroupMassFormula_Ge_mul
-- name    : PI.HwFix.UnitaryGroupMassFormula.Ge_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:59:47.592355+00:00
-- url     : https://prove2.me/theorems/b20351ff-36b6-499d-af92-e4c0ecbfe6a3
-- title:
--   Unitary Group Mass Formula: Ge mul
-- statement:
--   The Unitary Group Mass Formula construction uses the Ge mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/MonomialMemGe.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightFixedVectors/MonomialMemGe.lean#L34-L45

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

theorem PI.HwFix.UnitaryGroupMassFormula.Ge_mul {w : σ → ℕ} {a b : ℕ} {F G : MvPolynomial σ K} (hF : F ∈ Ge w a) (hG : G ∈ Ge w b) :
    F * G ∈ Ge w (a + b) := by sorry
