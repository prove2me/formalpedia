-- Prove2me | Theorems.hex_61.hex_f1.Thm_GlobalTheory_Proof_ColumnInclusionRenaming_rename_hw
-- name    : GlobalTheory.Proof.ColumnInclusionRenaming.rename_hw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:29:44.013414+00:00
-- url     : https://prove2.me/theorems/61f194fa-3170-5f6b-97ae-2cb1edfd2ad8
-- title:
--   Column Inclusion Renaming: rename hw
-- statement:
--   The Column Inclusion Renaming construction uses the rename hw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnInclusionRenaming.lean#L37-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnInclusionRenaming.lean#L37-L56

import Mathlib
import Definitions.hex_1b.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceSubstitution
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ExtensionSingularValues
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ColumnInclusionRenaming
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.Proof.ColumnInclusionRenaming.rename_hw {n₀ n₁ : ℕ} (h : n₀ ≤ n₁) (ν : Fin n₀ → ℕ) :
    rename (colIncl h n₁) (hw ℂ h ν) = hw ℂ (le_refl n₁) (rowNu (r := n₁) ν) := by sorry
