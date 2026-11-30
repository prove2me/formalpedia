-- Prove2me | Theorems.hex_c0.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_const_of_section_mem_range
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_const_of_section_mem_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:03:30.764898+00:00
-- url     : https://prove2.me/theorems/c077bbd2-c42b-41f8-9691-4a9a29e938e8
-- title:
--   Flat: exists const of section mem range
-- statement:
--   The Flat construction uses the exists const of section mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SectionTensorPullbackRingHomBijective.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SectionTensorPullbackRingHomBijective.lean#L8-L34

import Mathlib
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_45.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionTensorPullbackRingHomBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_const_of_section_mem_range : ∀ (n g : ℕ) (Λ : Type) [AddCommGroup Λ] [Countable Λ] (B : Set (Fin n → ℂ)), IsOpen B → IsPreconnected B → B.Nonempty → ∀ (P : (Fin n → ℂ) → (Λ →+ (Fin g → ℂ))) (s : (Fin n → ℂ) → (Fin g → ℂ)), (∀ x, DifferentiableOn ℂ (fun b => P b x) B) → DifferentiableOn ℂ s B → (∀ b ∈ B, s b ∈ (P b).range) → ∃ x : Λ, ∀ b ∈ B, s b = P b x := by sorry
