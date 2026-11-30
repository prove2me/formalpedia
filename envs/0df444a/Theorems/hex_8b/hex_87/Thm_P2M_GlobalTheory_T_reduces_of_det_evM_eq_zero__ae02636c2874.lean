-- Prove2me | Theorems.hex_8b.hex_87.Thm_P2M_GlobalTheory_T_reduces_of_det_evM_eq_zero__ae02636c2874
-- name    : P2M_GlobalTheory_T_reduces_of_det_evM_eq_zero__ae02636c2874
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:26:14.174873+00:00
-- url     : https://prove2.me/theorems/8b875f3a-f703-5e11-86cf-0449f040bc29
-- title:
--   P2 M Global Theory T reduces of det ev M eq zero  ae02636c2874: P2 M Global Theory T reduces of det ev M eq zero  ae02636c2874
-- statement:
--   The P2 M Global Theory T reduces of det ev M eq zero  ae02636c2874 construction uses the P2 M Global Theory T reduces of det ev M eq zero  ae02636c2874 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducesOfDetEvMEqZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducesOfDetEvMEqZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_0f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesOfDetEvMEqZero
import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_8b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesOfDetEvMEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_reduces_of_det_evM_eq_zero__ae02636c2874 : ∀ (Γ : Subgroup SL(2, ℤ)) (r : ℕ) (s : Fin r → SL(2, ℤ)) (w : Fin r → ℤ) (F : Fin r → ℍ → ℂ) (τ₀ : ℍ), IsReps Γ s → (∀ j, Odd (w j) ∧ IsMF Γ (w j) (F j)) → (evM s w F τ₀).det = 0 → Reduces Γ w F := by sorry

alias «GlobalTheory».«T».«reduces_of_det_evM_eq_zero'» := P2M_GlobalTheory_T_reduces_of_det_evM_eq_zero__ae02636c2874
