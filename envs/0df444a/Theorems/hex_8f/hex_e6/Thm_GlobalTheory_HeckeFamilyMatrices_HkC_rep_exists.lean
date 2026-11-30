-- Prove2me | Theorems.hex_8f.hex_e6.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_rep_exists
-- name    : GlobalTheory.HeckeFamilyMatrices.HkC.rep_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:08:04.741114+00:00
-- url     : https://prove2.me/theorems/8fe6effe-ea73-57f7-8cb2-a33bd80cccd4
-- title:
--   Hk C: rep exists
-- statement:
--   The Hk C construction uses the rep exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L143-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L143-L167

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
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
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
variable {Γ : Subgroup SL(2, ℤ)} {α : Matrix (Fin 2) (Fin 2) ℤ} {ι : Type} {δ : ι → Matrix (Fin 2) (Fin 2) ℤ}

theorem GlobalTheory.HeckeFamilyMatrices.HkC.rep_exists [Fintype ι] (hD : IsDCReps Γ α δ) (hα : α.det ≠ 0) (γ : Γ) :
    ∃ π : Equiv.Perm ι, ∃ g : ι → Γ, ∀ i, δ i * mat γ = mat (g i) * δ (π i) := by sorry
