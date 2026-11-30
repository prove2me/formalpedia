-- Prove2me | Theorems.hex_85.hex_c2.Thm_GlobalTheory_BurnsideMonoid_span_matrix_eq_top_of_isAlgClosed
-- name    : GlobalTheory.BurnsideMonoid.span_matrix_eq_top_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:38:01.557878+00:00
-- url     : https://prove2.me/theorems/85c2f8de-7dca-481a-8bbe-d0d404e5ef7f
-- title:
--   Burnside Monoid: span matrix eq top of is Alg Closed
-- statement:
--   The Burnside Monoid construction uses the span matrix eq top of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanEqTopOfIrreducibleOverAlgClosed.lean#L40-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanEqTopOfIrreducibleOverAlgClosed.lean#L40-L74

import Mathlib
import Definitions.hex_2b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanEqTopOfIrreducibleOverAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix
open GlobalTheory GlobalTheory.BurnsideMonoid
open scoped MonoidAlgebra

theorem GlobalTheory.BurnsideMonoid.span_matrix_eq_top_of_isAlgClosed {K : Type} [Field K] [IsAlgClosed K]
    {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Monoid Γ] (σ : Γ →* Matrix ι ι K)
    (h : ∀ W : Submodule K (ι → K), (∀ g, ∀ w ∈ W, σ g *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Submodule.span K (Set.range σ) = ⊤ := by sorry
