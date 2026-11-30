-- Prove2me | Theorems.hex_ac.hex_c7.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_map
-- name    : GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:07.957481+00:00
-- url     : https://prove2.me/theorems/acc7c37a-3c33-52ee-bfa6-db79204d0519
-- title:
--   Hk C: poly Slash map
-- statement:
--   The Hk C construction uses the poly Slash map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L106-L109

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC

theorem GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_map (w : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (q : ℂ[X]) :
    (slP w g q).map (starRingEnd ℂ) = slP w g (q.map (starRingEnd ℂ)) := by sorry
