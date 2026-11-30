-- Prove2me | Theorems.hex_69.hex_0b.Thm_PI_BICNZ_lim_psi_conj
-- name    : PI.BICNZ.lim_psi_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:38:54.65705+00:00
-- url     : https://prove2.me/theorems/690ba9e1-56f4-5901-a896-19669e7d1b45
-- title:
--   BICNZ: lim psi conj
-- statement:
--   The BICNZ construction uses the lim psi conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/LimRightLimit.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/LimRightLimit.lean#L42-L47

import Definitions.hex_0a.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_MeasurableTripleProduct
import Definitions.hex_82.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_LimRightLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
variable {k r : ℕ}

theorem PI.BICNZ.lim_psi_conj {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {H M : Mat k r} (hH : H ∈ UWset k r z)
    (hM : M ∈ Nset k r) :
    psi k r z cStd (H⁻¹ * M * H⁻¹⁻¹) = Complex.exp (Complex.I * ((lam k r z M : ℝ) : ℂ)) := by sorry
