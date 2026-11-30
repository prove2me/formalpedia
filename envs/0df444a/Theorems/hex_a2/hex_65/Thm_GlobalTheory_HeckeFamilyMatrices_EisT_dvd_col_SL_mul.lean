-- Prove2me | Theorems.hex_a2.hex_65.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_dvd_col_SL_mul
-- name    : GlobalTheory.HeckeFamilyMatrices.EisT.dvd_col_SL_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:06:57.039865+00:00
-- url     : https://prove2.me/theorems/a2652a96-3cc3-5183-9211-78c807265668
-- title:
--   Eis T: dvd col SL mul
-- statement:
--   The Eis T construction uses the dvd col SL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L75-L80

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

theorem GlobalTheory.HeckeFamilyMatrices.EisT.dvd_col_SL_mul (n : ℤ) (P : SL(2, ℤ)) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (n ∣ (mat P * A) 0 0 ∧ n ∣ (mat P * A) 1 0) ↔ (n ∣ A 0 0 ∧ n ∣ A 1 0) := by sorry
