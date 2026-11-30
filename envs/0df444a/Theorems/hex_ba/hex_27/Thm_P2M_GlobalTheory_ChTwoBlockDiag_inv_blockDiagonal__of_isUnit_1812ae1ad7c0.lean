-- Prove2me | Theorems.hex_ba.hex_27.Thm_P2M_GlobalTheory_ChTwoBlockDiag_inv_blockDiagonal__of_isUnit_1812ae1ad7c0
-- name    : P2M_GlobalTheory_ChTwoBlockDiag_inv_blockDiagonal__of_isUnit_1812ae1ad7c0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:36.697941+00:00
-- url     : https://prove2.me/theorems/ba27d069-0e2a-5a10-9400-1305e1446f21
-- title:
--   P2 M Global Theory Ch Two Block Diag inv block Diagonal  of is Unit 1812ae1ad7c0: P2 M Global Theory Ch Two Block Diag inv block Diagonal  of is Unit 1812ae1ad7c0
-- statement:
--   The P2 M Global Theory Ch Two Block Diag inv block Diagonal  of is Unit 1812ae1ad7c0 construction uses the P2 M Global Theory Ch Two Block Diag inv block Diagonal  of is Unit 1812ae1ad7c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L31-L38

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_be.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ChTwoBlockDiag
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [DecidableEq ι] {μ : ι → ℕ}
variable [Fintype ι]

theorem P2M_GlobalTheory_ChTwoBlockDiag_inv_blockDiagonal__of_isUnit_1812ae1ad7c0 (M : ∀ τ, Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ)
    (hu : ∀ τ, IsUnit (M τ).det) :
    (blockDiagonal' M)⁻¹ = blockDiagonal' fun τ => (M τ)⁻¹ := by sorry

alias «GlobalTheory».«ChTwoBlockDiag».«inv_blockDiagonal'_of_isUnit» := P2M_GlobalTheory_ChTwoBlockDiag_inv_blockDiagonal__of_isUnit_1812ae1ad7c0
