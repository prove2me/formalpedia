-- Prove2me | Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeFamilyMatrices_CobDim_loU_mem
-- name    : GlobalTheory.HeckeFamilyMatrices.CobDim.loU_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:08:04.949135+00:00
-- url     : https://prove2.me/theorems/517836b4-4689-5ebd-9d42-93f17b95e277
-- title:
--   Cob Dim: lo U mem
-- statement:
--   The Cob Dim construction uses the lo U mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankEichlerShimuraCoboundariesOfGammaLe.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankEichlerShimuraCoboundariesOfGammaLe.lean#L27-L29

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_9d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCoboundariesOfGammaLe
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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CobDim

theorem GlobalTheory.HeckeFamilyMatrices.CobDim.loU_mem (M : ℕ) : loU M ∈ CongruenceSubgroup.Gamma M := by sorry
