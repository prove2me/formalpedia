-- Prove2me | Theorems.hex_ca.hex_67.Thm_GlobalTheory_DivTransfer_exists_mat
-- name    : GlobalTheory.DivTransfer.exists_mat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:53.489332+00:00
-- url     : https://prove2.me/theorems/ca6780b4-4220-56f3-87f1-db56553cb619
-- title:
--   Div Transfer: exists mat
-- statement:
--   The Div Transfer construction uses the exists mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L17-L28

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors
import Theorems.hex_e6.hex_61.Thm_Formalism_HN_QuotientRealization_exists_mat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivTransfer
open scoped Matrix
open Formalism.UG
variable {K : Type} [Field K] {n : ℕ} {O : Subring K}

theorem GlobalTheory.DivTransfer.exists_mat {A C : Matrix (Fin n) (Fin n) K}
    (h : ∀ w : Fin n → K, (∀ i, w i ∈ O) → ∃ z : Fin n → K, (∀ i, z i ∈ O) ∧ A *ᵥ w = C *ᵥ z) :
    ∃ H : Matrix (Fin n) (Fin n) K, (∀ i j, H i j ∈ O) ∧ A = C * H := by sorry
