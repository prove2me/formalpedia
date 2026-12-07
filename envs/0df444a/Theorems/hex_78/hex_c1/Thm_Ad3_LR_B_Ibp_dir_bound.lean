-- Prove2me | Theorems.hex_78.hex_c1.Thm_Ad3_LR_B_Ibp_dir_bound
-- name    : Ad3.LR.B.Ibp.dir_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:01.817105+00:00
-- url     : https://prove2.me/theorems/78c19deb-a019-58db-82e0-47391418d284
-- title:
--   Ibp: dir bound
-- statement:
--   The Ibp construction uses the dir bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L178-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L178-L219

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

theorem Ad3.LR.B.Ibp.dir_bound (N : ℕ) (Ψ : M23 → ℂ) (B : ℝ) (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hB : ∀ n ≤ N, ∀ X : M23, (1 + ‖X‖) ^ (N + 8) * ‖iteratedFDeriv ℝ n Ψ X‖ ≤ B)
    (h : M22) (hdet : (Matrix.of h).det ≠ 0) (β : ℝ) (i : Fin 2) (n : ℕ) (hn : n ≤ N) :
    (2 * Real.pi * |β| * |eta h i|) ^ n * ‖innB Ψ h β‖ ≤
      B / (1 + ‖h‖) ^ N * (|(Matrix.of h).det|⁻¹ * ∫ y : Fin 2 → ℝ, (1 + ‖y‖) ^ (-(8 : ℝ))) := by sorry
