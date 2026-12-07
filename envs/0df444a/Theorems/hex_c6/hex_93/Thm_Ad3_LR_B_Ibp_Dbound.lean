-- Prove2me | Theorems.hex_c6.hex_93.Thm_Ad3_LR_B_Ibp_Dbound
-- name    : Ad3.LR.B.Ibp.Dbound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:20.628709+00:00
-- url     : https://prove2.me/theorems/c693c385-8a6a-5321-9e5a-7efabc8e25dd
-- title:
--   Ibp: Dbound
-- statement:
--   The Ibp construction uses the Dbound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L122-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L122-L142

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

theorem Ad3.LR.B.Ibp.Dbound (N : ℕ) (Ψ : M23 → ℂ) (B : ℝ)
    (hB : ∀ n ≤ N, ∀ X : M23, (1 + ‖X‖) ^ (N + 8) * ‖iteratedFDeriv ℝ n Ψ X‖ ≤ B)
    (h : M22) (n : ℕ) (hn : n ≤ N) (E0 : M23) (hE : ‖E0‖ ≤ 1) (x : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ n Ψ (Pm h x) (fun _ => E0)‖ ≤
      B / (1 + ‖h‖) ^ N * (1 + ‖Matrix.of h *ᵥ x‖) ^ (-(8 : ℝ)) := by sorry
