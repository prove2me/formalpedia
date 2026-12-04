-- Prove2me | Theorems.hex_74.hex_56.Thm_GlobalTheory_GraphIntertwiner_exists_intertwiner_of_group
-- name    : GlobalTheory.GraphIntertwiner.exists_intertwiner_of_group
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:54:46.494043+00:00
-- url     : https://prove2.me/theorems/745633c3-1c5b-4a62-9219-2d26c1f9eb08
-- title:
--   Graph Intertwiner: exists intertwiner of group
-- statement:
--   The Graph Intertwiner construction uses the exists intertwiner of group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntertwinerNonzeroOnGeneratingSet.lean#L39-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntertwinerNonzeroOnGeneratingSet.lean#L39-L133

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_e7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerNonzeroOnGeneratingSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.GraphIntertwiner

theorem GlobalTheory.GraphIntertwiner.exists_intertwiner_of_group {n : ℕ} (G : Set (Matrix (Fin n) (Fin n) ℂ)) (h1 : 1 ∈ G)
    (hmul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G) (hinv : ∀ a ∈ G, ∃ b ∈ G, a * b = 1)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V))
    (hρ : IsURepOn G ρ) (hirr : IsIrredOn G ρ) (hπ : IsURepOn G π)
    (T : H →ₗ[ℂ] V) (Y₀ : Set H) (y₀ a₀ : H) (hy₀ : y₀ ∈ Y₀) (hT : T y₀ ≠ 0)
    (hco : ∀ y ∈ Y₀, ∀ g ∈ G, ⟪a₀, ρ g y⟫_ℂ = ⟪T y₀, π g (T y)⟫_ℂ) :
    ∃ B : H →L[ℂ] V, B ≠ 0 ∧ ∀ g ∈ G, ∀ x, B (ρ g x) = π g (B x) := by sorry
