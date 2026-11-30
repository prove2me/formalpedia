-- Prove2me | Theorems.hex_5e.hex_71.Thm_PI_BICNZ_lim_pi_inner
-- name    : PI.BICNZ.lim_pi_inner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:55:05.834211+00:00
-- url     : https://prove2.me/theorems/5e71b89c-a189-4b58-8a07-f69ad4319b41
-- title:
--   BICNZ: lim pi inner
-- statement:
--   The BICNZ construction uses the lim pi inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/LimRightLimit.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/LimRightLimit.lean#L27-L36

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

theorem PI.BICNZ.lim_pi_inner {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] {U : Set (Mat k r)}
    {π : Mat k r → (Wp →L[ℂ] Wp)} (hπ : IsCRepOn U π) (hu : ∀ h ∈ U, ∀ v, ‖π h v‖ = ‖v‖)
    {H : Mat k r} (hH : H ∈ U) (hHi : H⁻¹ ∈ U) (hHu : IsUnit H.det) (ξ : Wp) :
    ⟪π H⁻¹ ξ, ξ⟫_ℂ = ⟪ξ, π H ξ⟫_ℂ := by sorry
