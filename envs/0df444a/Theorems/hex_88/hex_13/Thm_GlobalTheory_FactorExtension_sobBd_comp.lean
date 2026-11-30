-- Prove2me | Theorems.hex_88.hex_13.Thm_GlobalTheory_FactorExtension_sobBd_comp
-- name    : GlobalTheory.FactorExtension.sobBd_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:12:26.74722+00:00
-- url     : https://prove2.me/theorems/88135757-cad3-5a56-8514-b43764a36773
-- title:
--   Factor Extension: sob Bd comp
-- statement:
--   The Factor Extension construction uses the sob Bd comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SobBdSeminorm.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SobBdSeminorm.lean#L96-L100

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

theorem GlobalTheory.FactorExtension.sobBd_comp [TopologicalSpace E] [IsTopologicalAddGroup E] {ε : Fin n → Bool}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {p : ℕ → Seminorm ℂ E} (hp : WithSeminorms p) {L : H →ₗ[ℂ] E}
    (hL : L ∈ sobBd ε σ p) (e : E →L[ℂ] E) : (e : E →ₗ[ℂ] E) ∘ₗ L ∈ sobBd ε σ p := by sorry
