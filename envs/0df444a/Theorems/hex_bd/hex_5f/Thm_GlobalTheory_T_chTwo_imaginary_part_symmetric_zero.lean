-- Prove2me | Theorems.hex_bd.hex_5f.Thm_GlobalTheory_T_chTwo_imaginary_part_symmetric_zero
-- name    : GlobalTheory.T.chTwo_imaginary_part_symmetric_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:30:39.145102+00:00
-- url     : https://prove2.me/theorems/bd5f4051-886d-48ed-b874-e6a3c2b2e789
-- title:
--   T: ch Two imaginary part symmetric zero
-- statement:
--   The T construction uses the ch Two imaginary part symmetric zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoImaginaryPartSymmetricZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoImaginaryPartSymmetricZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZero
import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chTwo_imaginary_part_symmetric_zero : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {g : ℕ} {Z : E → Matrix (Fin g) (Fin g) ℂ} {W : Set E} {w : E}, IsOpen W → w ∈ W → (∀ i k, DifferentiableOn ℂ (fun x => Z x i k) W) → (∀ x ∈ W, (Z x).IsSymm) → IsUnit ((Z w).map fun c => ((c.im : ℝ) : ℂ)).det → ∀ ξ₁ η₁ ξ₂ η₂ : E, chTwo (fun x => (Z x).map fun c => ((c.im : ℝ) : ℂ)) w ξ₁ η₁ ξ₂ η₂ = 0 := by sorry
