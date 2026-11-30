-- Prove2me | Theorems.hex_cc.hex_e6.Thm_GlobalTheory_exists_ratMatrix_iff
-- name    : GlobalTheory.exists_ratMatrix_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:16.971595+00:00
-- url     : https://prove2.me/theorems/cce6c1ce-0bd0-4757-ad65-2d48b0d64088
-- title:
--   Global Theory: exists rat Matrix iff
-- statement:
--   The Global Theory construction uses the exists rat Matrix iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L11-L18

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

theorem GlobalTheory.exists_ratMatrix_iff {n : Type} (A : Matrix n n ℝ) :
    (∀ i j, ∃ q : ℚ, A i j = q) ↔ ∃ B : Matrix n n ℚ, B.map (Rat.castHom ℝ) = A := by sorry
