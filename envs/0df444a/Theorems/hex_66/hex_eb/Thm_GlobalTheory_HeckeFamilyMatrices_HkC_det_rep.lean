-- Prove2me | Theorems.hex_66.hex_eb.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_det_rep
-- name    : GlobalTheory.HeckeFamilyMatrices.HkC.det_rep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:01.109557+00:00
-- url     : https://prove2.me/theorems/66ebdb34-91cd-5f1d-b585-7e7ee20fa60d
-- title:
--   Hk C: det rep
-- statement:
--   The Hk C construction uses the det rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L123-L125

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

theorem GlobalTheory.HeckeFamilyMatrices.HkC.det_rep (hD : IsDCReps Γ α δ) (i : ι) : (δ i).det = α.det := by sorry
