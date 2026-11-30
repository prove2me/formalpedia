-- Prove2me | Theorems.hex_d1.hex_c8.Thm_GlobalTheory_T_heckeUlRepresentatives_right_mul_perm
-- name    : GlobalTheory.T.heckeUlRepresentatives_right_mul_perm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:18:03.073538+00:00
-- url     : https://prove2.me/theorems/d1c821f1-b849-53d7-9221-0754ce8c1bbe
-- title:
--   T: hecke Ul Representatives right mul perm
-- statement:
--   The T construction uses the hecke Ul Representatives right mul perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUlRepresentativesRightMulPermStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUlRepresentativesRightMulPermStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlRepresentativesRightMulPerm
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_40.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlRepresentativesRightMulPermStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeUlRepresentatives_right_mul_perm : ∀ (N l : ℕ), 5 ≤ N → l.Prime → ¬ l ∣ N → ∀ γ : Lev N l, ∃ π : Equiv.Perm (Fin l), ∀ i, ∃ γ' : Lev N l, ulFam l i * mat γ = mat γ' * ulFam l (π i) := by sorry
