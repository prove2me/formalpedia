-- Prove2me | Theorems.hex_d9.hex_30.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_hk_apply
-- name    : GlobalTheory.HeckeFamilyMatrices.HkC.hk_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:07:59.674132+00:00
-- url     : https://prove2.me/theorems/d930dcff-9c1d-5418-a661-b5ae75b91183
-- title:
--   Hk C: hk apply
-- statement:
--   The Hk C construction uses the hk apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L169-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L169-L179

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

theorem GlobalTheory.HeckeFamilyMatrices.HkC.hk_apply [Fintype ι] (w : ℕ) (hD : IsDCReps Γ α δ) (hα : α.det ≠ 0) (z : Γ → ℂ[X]) (γ : Γ)
    (π : Equiv.Perm ι) (g : ι → Γ) (hg : ∀ i, δ i * mat γ = mat (g i) * δ (π i)) :
    hk Γ w δ z γ = ∑ i, slP w (δ (π i)) (z (g i)) := by sorry
