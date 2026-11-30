-- Prove2me | Theorems.hex_7d.hex_2a.Thm_GlobalTheory_MomOne_exists_linear_sq
-- name    : GlobalTheory.MomOne.exists_linear_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:03:06.731149+00:00
-- url     : https://prove2.me/theorems/7d2a4aec-0437-45ac-a58e-a7c3c1baa65a
-- title:
--   Mom One: exists linear sq
-- statement:
--   The Mom One construction uses the exists linear sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralLeOfHighest.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralLeOfHighest.lean#L30-L42

import Mathlib
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_19.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralLeOfHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MomOne
open PI.UpqRep
variable {X Ω : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [MeasurableSpace Ω] {μ : Measure Ω}

theorem GlobalTheory.MomOne.exists_linear_sq {V : Type} [AddCommGroup V] [Module ℂ V] (T : V → Ω → X)
    (hadd : ∀ v w, T (v + w) =ᵐ[μ] T v + T w) (hsm : ∀ (a : ℂ) v, T (a • v) =ᵐ[μ] a • T v)
    (hL : ∀ v, MemLp (T v) 2 μ) :
    ∃ F : V →ₗ[ℂ] Lp X 2 μ, ∀ v, ∫⁻ x, ENNReal.ofReal (‖T v x‖ ^ 2) ∂μ = ENNReal.ofReal (‖F v‖ ^ 2) := by sorry
