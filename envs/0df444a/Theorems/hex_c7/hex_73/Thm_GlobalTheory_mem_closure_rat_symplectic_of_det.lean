-- Prove2me | Theorems.hex_c7.hex_73.Thm_GlobalTheory_mem_closure_rat_symplectic_of_det
-- name    : GlobalTheory.mem_closure_rat_symplectic_of_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:31.026299+00:00
-- url     : https://prove2.me/theorems/c773d37d-3297-4e9f-b601-ffbb0dad96a8
-- title:
--   Global Theory: mem closure rat symplectic of det
-- statement:
--   The Global Theory construction uses the mem closure rat symplectic of det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L54-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L54-L136

import Mathlib
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {l : Type} [Fintype l] [DecidableEq l]

theorem GlobalTheory.mem_closure_rat_symplectic_of_det (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hγ : γ ∈ symplecticGroup l ℝ) (hd : (1 + γ).det ≠ 0) :
    γ ∈ closure {A : Matrix (l ⊕ l) (l ⊕ l) ℝ | A ∈ symplecticGroup l ℝ ∧
      ∃ B : Matrix (l ⊕ l) (l ⊕ l) ℚ, B.map (Rat.castHom ℝ) = A} := by sorry
