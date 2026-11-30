-- Prove2me | Theorems.hex_89.hex_63.Thm_GlobalTheory_exists_invertible_matrix_rows_span
-- name    : GlobalTheory.exists_invertible_matrix_rows_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:47:47.082427+00:00
-- url     : https://prove2.me/theorems/8963fdd7-2c6d-428b-a505-e41b716ea5a3
-- title:
--   Global Theory: exists invertible matrix rows span
-- statement:
--   The Global Theory construction uses the exists invertible matrix rows span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubspaceAdaptedBasisChangeExists.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubspaceAdaptedBasisChangeExists.lean#L7-L41

import Mathlib
import Definitions.hex_de.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubspaceAdaptedBasisChangeExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory

theorem GlobalTheory.exists_invertible_matrix_rows_span : ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] [DecidableEq κ] (Y₀ : Submodule F (κ → F)),
    ∃ P : Matrix κ κ F, IsUnit P.det ∧ ∃ s : Set κ, (∀ i ∈ s, P i ∈ Y₀) ∧
      ∀ y ∈ Y₀, ∃ c : κ → F, (∀ i ∉ s, c i = 0) ∧ y = Matrix.vecMul c P := by sorry
