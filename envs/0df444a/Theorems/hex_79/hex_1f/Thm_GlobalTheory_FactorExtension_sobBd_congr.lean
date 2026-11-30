-- Prove2me | Theorems.hex_79.hex_1f.Thm_GlobalTheory_FactorExtension_sobBd_congr
-- name    : GlobalTheory.FactorExtension.sobBd_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:12:47.363881+00:00
-- url     : https://prove2.me/theorems/791f8b62-1f26-5f70-a26e-e2a5ce343f03
-- title:
--   Factor Extension: sob Bd congr
-- statement:
--   The Factor Extension construction uses the sob Bd congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SobBdSeminorm.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SobBdSeminorm.lean#L64-L68

import Mathlib
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobBdSeminorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.Theta Formalism.MainNotions.S GlobalTheory.SmoothGlob
open GlobalTheory GlobalTheory.FactorExtension
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {E : Type} [AddCommGroup E] [Module ℂ E]

theorem GlobalTheory.FactorExtension.sobBd_congr {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {p : ℕ → Seminorm ℂ E}
    {L L' : H →ₗ[ℂ] E} (hL : L ∈ sobBd ε σ p) (h : ∀ w, SmoothVec (lieSet ε) σ w → L' w = L w) :
    L' ∈ sobBd ε σ p := by sorry
