-- Prove2me | Theorems.hex_b6.hex_cc.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_norm_square
-- name    : PI.UnitaryGroupMassFormula.UnimodLocStd.norm_square
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T05:40:40.211895+00:00
-- url     : https://prove2.me/theorems/b6cca37b-10e7-41b0-b80e-a125e0eda792
-- title:
--   Unimod Loc Std: norm square
-- statement:
--   The Unimod Loc Std construction uses the norm square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnimodularLocalStandard/DescentStep.lean#L74-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnimodularLocalStandard/DescentStep.lean#L74-L155

import Definitions.hex_19.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_IsKTheta
import Definitions.hex_10.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_DescentStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Polynomial
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnimodLocStd
open PI.ULS
variable {a : ℕ} {b c : ℤ} {d : ℕ}

theorem PI.UnitaryGroupMassFormula.UnimodLocStd.norm_square (hok : CmOK a b c d) {γ : ℂ} (hγ : IsK b d γ) {p q : ℤ} (hp : ¬ (d : ℤ) ∣ p)
    (hq : ¬ (d : ℤ) ∣ q) (hN : γ * conj γ = (p : ℂ) / q) : ∃ s : ℤ, (d : ℤ) ∣ s ^ 2 * q - p := by sorry
