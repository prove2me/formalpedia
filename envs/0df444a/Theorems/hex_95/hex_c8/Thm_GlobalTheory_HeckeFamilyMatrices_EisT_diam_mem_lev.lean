-- Prove2me | Theorems.hex_95.hex_c8.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_diam_mem_lev
-- name    : GlobalTheory.HeckeFamilyMatrices.EisT.diam_mem_lev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:06:44.151889+00:00
-- url     : https://prove2.me/theorems/95c87632-d3d7-5262-a02b-707c189be93a
-- title:
--   Eis T: diam mem lev
-- statement:
--   The Eis T construction uses the diam mem lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L266-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L266-L287

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise

theorem GlobalTheory.HeckeFamilyMatrices.EisT.diam_mem_lev (N l q : ℕ) (hqN : (N : ℤ) ∣ (q : ℤ) - 1) (σ : SL(2, ℤ)) (h : IsDiam N l (q : ZMod N) σ) :
    σ ∈ Lev N l := by sorry
