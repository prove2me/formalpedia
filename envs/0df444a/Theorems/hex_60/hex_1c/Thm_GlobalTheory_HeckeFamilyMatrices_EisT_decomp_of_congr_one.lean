-- Prove2me | Theorems.hex_60.hex_1c.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_decomp_of_congr_one
-- name    : GlobalTheory.HeckeFamilyMatrices.EisT.decomp_of_congr_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:06:52.016963+00:00
-- url     : https://prove2.me/theorems/601c25e1-9463-5544-bdbe-d7738fdd4f97
-- title:
--   Eis T: decomp of congr one
-- statement:
--   The Eis T construction uses the decomp of congr one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L13-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L13-L68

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

theorem GlobalTheory.HeckeFamilyMatrices.EisT.decomp_of_congr_one (M q : ℕ) (B : Matrix (Fin 2) (Fin 2) ℤ) (hq : q.Prime) (hqM : (M : ℤ) ∣ (q : ℤ) - 1)
    (hdet : B.det = q) (h0 : (M : ℤ) ∣ B 0 0 - 1) (h1 : (M : ℤ) ∣ B 1 0) :
    ∃ e : SL(2, ℤ), e ∈ Gamma M ∧ ∃ b : ℤ,
      B = mat e * (if (q : ℤ) ∣ B 0 0 ∧ (q : ℤ) ∣ B 1 0 then !![(q : ℤ), b; 0, 1] else !![1, b; 0, (q : ℤ)]) := by sorry
