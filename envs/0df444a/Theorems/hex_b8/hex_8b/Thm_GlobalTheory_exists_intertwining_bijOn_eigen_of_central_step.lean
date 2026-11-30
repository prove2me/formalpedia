-- Prove2me | Theorems.hex_b8.hex_8b.Thm_GlobalTheory_exists_intertwining_bijOn_eigen_of_central_step
-- name    : GlobalTheory.exists_intertwining_bijOn_eigen_of_central_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:52.410269+00:00
-- url     : https://prove2.me/theorems/b88bbb40-cc1f-5c06-8d9e-2a561df31306
-- title:
--   Global Theory: exists intertwining bij On eigen of central step
-- statement:
--   The Global Theory construction uses the exists intertwining bij On eigen of central step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharacterIsolate.lean#L53-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharacterIsolate.lean#L53-L229

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_59.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharacterIsolate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
noncomputable section
open GlobalTheory
open CentralStepEigen

theorem GlobalTheory.exists_intertwining_bijOn_eigen_of_central_step :
    ∀ {G V X : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G X) (N : ℕ) (S : Fin (N + 1) → Subrepresentation ρ),
    Monotone S → S 0 = ⊥ → S (Fin.last N) = ⊤ → ∀ (z : G), (∀ g, g * z = z * g) → ∀ (t₀ : Fin N) (a : ℂ),
    Nonempty ((subQuot (S t₀.succ) (S t₀.castSucc)).Equiv σ) → (∀ y, σ z y = a • y) →
    (∀ t, t ≠ t₀ → ∃ q : Polynomial ℂ, q.eval a ≠ 0 ∧
      ∀ w ∈ (S t.succ).toSubmodule, Polynomial.aeval (ρ z) q w ∈ (S t.castSucc).toSubmodule) →
    ∃ p : ρ.IntertwiningMap σ, (∀ y, ∃ v, ρ z v = a • v ∧ p v = y) ∧
      ∀ v, ρ z v = a • v → p v = 0 → v = 0 := by sorry
