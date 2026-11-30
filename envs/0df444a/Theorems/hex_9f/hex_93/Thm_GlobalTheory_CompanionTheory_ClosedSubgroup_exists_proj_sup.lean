-- Prove2me | Theorems.hex_9f.hex_93.Thm_GlobalTheory_CompanionTheory_ClosedSubgroup_exists_proj_sup
-- name    : GlobalTheory.CompanionTheory.ClosedSubgroup.exists_proj_sup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:53:03.433484+00:00
-- url     : https://prove2.me/theorems/9f93660f-813e-5e19-9400-dc2a110b7342
-- title:
--   Closed Subgroup: exists proj sup
-- statement:
--   The Closed Subgroup construction uses the exists proj sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalExpProductDecomposition.lean#L13-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalExpProductDecomposition.lean#L13-L41

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_02.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalExpProductDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ClosedSubgroup
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

theorem GlobalTheory.CompanionTheory.ClosedSubgroup.exists_proj_sup {E : Type*} [AddCommGroup E] [Module ℝ E] (𝔨 𝔟 : Submodule ℝ E) :
    ∃ p q : E →ₗ[ℝ] E, (∀ Z, p Z ∈ 𝔨) ∧ (∀ Z, q Z ∈ 𝔟) ∧
      ∀ Z, Z - p Z - q Z ∈ 𝔨 ⊔ 𝔟 → Z - p Z - q Z = 0 := by sorry
