-- Prove2me | Theorems.hex_b5.hex_a9.Thm_GlobalTheory_EichlerSum_eichler_finset_sum
-- name    : GlobalTheory.EichlerSum.eichler_finset_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:07:39.707167+00:00
-- url     : https://prove2.me/theorems/b5a9138e-5d12-5b73-9470-b946759fafdf
-- title:
--   Eichler Sum: eichler finset sum
-- statement:
--   The Eichler Sum construction uses the eichler finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralFromIFinsetSum.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralFromIFinsetSum.lean#L29-L39

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_21.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromIFinsetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.EichlerSum

theorem GlobalTheory.EichlerSum.eichler_finset_sum (w : ℕ) {ι : Type} [Fintype ι] (g : ι → ℍ → ℂ)
    (hg : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g i)) (τ : ℍ) :
    eichler w (∑ i, g i) τ = ∑ i, eichler w (g i) τ := by sorry
