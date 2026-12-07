-- Prove2me | Theorems.hex_58.hex_c3.Thm_Ad3_LR_B_Ibp_phase
-- name    : Ad3.LR.B.Ibp.phase
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:19.447494+00:00
-- url     : https://prove2.me/theorems/58c3299e-2346-518e-9734-8ea18b471b46
-- title:
--   Ibp: phase
-- statement:
--   The Ibp construction uses the phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L167-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L167-L176

import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.LR Ad3.LR.B
open Ad3.LR.B.Ibp

theorem Ad3.LR.B.Ibp.phase (β : ℝ) : ∃ T : (Fin 2 → ℝ) →L[ℝ] ℂ, (∀ x, psiR (-(β * x 1)) = Complex.exp (T x)) ∧
    (∀ v, T v = 2 * Real.pi * Complex.I * β * (v 1 : ℂ)) ∧ ∀ x, ‖Complex.exp (T x)‖ = 1 := by sorry
