-- Prove2me | Theorems.hex_a9.hex_17.Thm_GlobalTheory_GraphIntertwiner_starProjection_comm
-- name    : GlobalTheory.GraphIntertwiner.starProjection_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:54:40.089982+00:00
-- url     : https://prove2.me/theorems/a91754d8-313a-48e7-a0de-3ec8cb0e25ca
-- title:
--   Graph Intertwiner: star Projection comm
-- statement:
--   The Graph Intertwiner construction uses the star Projection comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntertwinerNonzeroOnGeneratingSet.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntertwinerNonzeroOnGeneratingSet.lean#L8-L17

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

theorem GlobalTheory.GraphIntertwiner.starProjection_comm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Γ : Submodule ℂ E) [Γ.HasOrthogonalProjection] (s t : E →L[ℂ] E)
    (hs : ∀ u v, ⟪s u, s v⟫_ℂ = ⟪u, v⟫_ℂ) (hst : ∀ v, s (t v) = v)
    (hsΓ : ∀ v ∈ Γ, s v ∈ Γ) (htΓ : ∀ v ∈ Γ, t v ∈ Γ) (x : E) :
    Γ.starProjection (s x) = s (Γ.starProjection x) := by sorry
