-- Prove2me | Theorems.hex_62.hex_21.Thm_Formalism_MainNotions_S_Pv_QuotUniq_lintegral_eq_weight
-- name    : Formalism.MainNotions.S.Pv.QuotUniq.lintegral_eq_weight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:59:19.4721+00:00
-- url     : https://prove2.me/theorems/6221fb70-70ce-4b27-b5c1-95938bcb3710
-- title:
--   Quot Uniq: lintegral eq weight
-- statement:
--   The Quot Uniq construction uses the lintegral eq weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/QuotUniq.lean#L37-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/QuotUniq.lean#L37-L58

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_07.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuotientInvariantMeasurability_MeasurableAvgS
import Definitions.hex_10.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_QuotUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.QuotUniq
open Formalism.QuantumDeterminants Formalism.MainNotions.S
open PI PI.QuotInvW
variable {m : ℕ} {G S : Set (Matrix (Fin m) (Fin m) ℂ)} {μG μS ν ν' : Measure (MtM m)}

theorem Formalism.MainNotions.S.Pv.QuotUniq.lintegral_eq_weight (h : QuotientSetting G S μG μS ν) {ρ : MtM m → ℝ≥0∞} (hρm : Measurable ρ)
    (hρ0 : ∀ x, ρ x ≠ 0) (hρi : ∫⁻ x, ρ x ∂μG ≠ ⊤) {F : MtM m → ℝ≥0∞} (hF : Measurable F)
    (hFi : ∀ s ∈ S, ∀ x : MtM m, Matrix.of x ∈ G → F (mm s x) = F x) :
    ∫⁻ x, F x ∂ν = ∫⁻ x, F x * (avgS μS ρ x)⁻¹ * ρ x ∂μG := by sorry
