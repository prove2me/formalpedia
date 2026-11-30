-- Prove2me | Theorems.hex_57.hex_75.Thm_PI_TCS_admissible_stable_under_frame_change
-- name    : PI.TCS.admissible_stable_under_frame_change
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:53:33.268403+00:00
-- url     : https://prove2.me/theorems/577503d9-732c-586a-ba07-acbdcc1647bf
-- title:
--   TCS: admissible stable under frame change
-- statement:
--   The TCS construction uses the admissible stable under frame change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/AdmissibleStableUnderFrameChange.lean#L123-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/AdmissibleStableUnderFrameChange.lean#L123-L177

import Mathlib
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
import Definitions.hex_be.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_AdmissibleStableUnderFrameChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.TCS.admissible_stable_under_frame_change {T T' : E} (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (F : LFlag S r T) (x F₂ : LFlag S r T')
    (hFz : F.fl.z ∈ Λ) (hFc : IsFixedConv Λ g F) (hxz : x.fl.z ∈ Λ) (hxc : IsFixedConv Λ g x)
    (hadm : IsAdmissible Λ g F x) (n : S.V ≃ₗ[E] S.V) (hn : n ∈ NLam Λ F) (m : S.V ≃ₗ[E] S.V)
    (hm : m ∈ NLam Λ x) (hfr : ∀ a, frame F₂ a = n (m (frame x a))) : IsAdmissible Λ g F F₂ := by sorry
