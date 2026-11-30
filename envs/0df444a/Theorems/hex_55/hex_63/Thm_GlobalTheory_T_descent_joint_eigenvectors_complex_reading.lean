-- Prove2me | Theorems.hex_55.hex_63.Thm_GlobalTheory_T_descent_joint_eigenvectors_complex_reading
-- name    : GlobalTheory.T.descent_joint_eigenvectors_complex_reading
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:16:52.476722+00:00
-- url     : https://prove2.me/theorems/55636d47-10da-4960-a044-b852dbcc09ad
-- title:
--   T: descent joint eigenvectors complex reading
-- statement:
--   The T construction uses the descent joint eigenvectors complex reading property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DescentJointEigenvectorsComplexReadingStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DescentJointEigenvectorsComplexReadingStatement.lean#L5-L6

import Mathlib
import Definitions.hex_b5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DescentJointEigenvectorsComplexReading
import Mathlib
import Definitions.hex_e3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DescentJointEigenvectorsComplexReadingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.descent_joint_eigenvectors_complex_reading : ∀ {K V W ι κ : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W] (f : K →+* ℂ) (e : V →ₛₗ[f] W) (G : Submodule K V), (∀ v ∈ G, e v = 0 → v = 0) → ∀ (T : κ → Module.End K V) (T' : κ → Module.End ℂ W) (I : Set κ), (∀ k ∈ I, ∀ v, e (T k v) = T' k (e v)) → ∀ (Part : ι → Submodule ℂ W) (s : Set ι) (lam : ι → κ → K), (∀ σ ∈ s, ∀ k ∈ I, ∀ w ∈ Part σ, T' k w = f (lam σ k) • w) → (∀ v, e v ∈ ⨆ σ ∈ s, Part σ → v ∈ G) → ∀ v, e v ∈ ⨆ σ ∈ s, Part σ → v ∈ ⨆ σ ∈ s, G ⊓ ⨅ k ∈ I, Module.End.eigenspace (T k) (lam σ k) := by sorry
