-- Prove2me | Theorems.hex_81.hex_60.Thm_GlobalTheory_T_chTwo_block_diagonal_sum
-- name    : GlobalTheory.T.chTwo_block_diagonal_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:17:32.936042+00:00
-- url     : https://prove2.me/theorems/8160e872-d538-47d0-ae7b-e6787deda9db
-- title:
--   T: ch Two block diagonal sum
-- statement:
--   The T construction uses the ch Two block diagonal sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_be.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSum
import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_4a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSumStatement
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

theorem GlobalTheory.T.chTwo_block_diagonal_sum : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] [DecidableEq ι] {μ : ι → ℕ} {H : ∀ τ, E → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ} {z : E}, (∀ τ, MContDiffAt 2 (H τ) z) → (∀ τ, IsUnit (H τ z).det) → ∀ ξ₁ η₁ ξ₂ η₂ : E, chTwo (fun x => Matrix.blockDiagonal' fun τ => H τ x) z ξ₁ η₁ ξ₂ η₂ = ∑ τ, chTwo (H τ) z ξ₁ η₁ ξ₂ η₂ := by sorry
