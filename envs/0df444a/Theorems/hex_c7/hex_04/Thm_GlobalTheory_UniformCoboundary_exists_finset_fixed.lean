-- Prove2me | Theorems.hex_c7.hex_04.Thm_GlobalTheory_UniformCoboundary_exists_finset_fixed
-- name    : GlobalTheory.UniformCoboundary.exists_finset_fixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:49:27.991021+00:00
-- url     : https://prove2.me/theorems/c704ac83-5c5d-43d9-ab5e-a4c6e146f74b
-- title:
--   Uniform Coboundary: exists finset fixed
-- statement:
--   The Uniform Coboundary construction uses the exists finset fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryOfPadicAlgClUniformApprox.lean#L6-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoboundaryOfPadicAlgClUniformApprox.lean#L6-L29

import Mathlib
import Definitions.hex_ef.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryOfPadicAlgClUniformApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.UniformCoboundary

theorem GlobalTheory.UniformCoboundary.exists_finset_fixed {K : Type} [Field K] {Γ : Type} (S : Set Γ)
    (M : Γ → Matrix (Fin 2) (Fin 2) K) :
    ∃ T : Finset Γ, (↑T ⊆ S) ∧
      ∀ v : Fin 2 → K, (∀ t ∈ T, M t *ᵥ v = v) → ∀ s ∈ S, M s *ᵥ v = v := by sorry
