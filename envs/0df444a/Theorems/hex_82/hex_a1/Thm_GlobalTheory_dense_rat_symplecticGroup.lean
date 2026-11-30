-- Prove2me | Theorems.hex_82.hex_a1.Thm_GlobalTheory_dense_rat_symplecticGroup
-- name    : GlobalTheory.dense_rat_symplecticGroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:19:57.601035+00:00
-- url     : https://prove2.me/theorems/82a15041-8823-4025-82d3-6adfcfcfd40e
-- title:
--   Global Theory: dense rat symplectic Group
-- statement:
--   The Global Theory construction uses the dense rat symplectic Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L221-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatDetNeZeroOfSymplectic.lean#L221-L270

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

theorem GlobalTheory.dense_rat_symplecticGroup :
    Dense {γ : Matrix.symplecticGroup l ℝ |
      ∀ i j, ∃ q : ℚ, (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ) i j = q} := by sorry
