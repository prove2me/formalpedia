-- Prove2me | Theorems.hex_68.hex_60.Thm_P2M_GlobalTheory_ChTwoBlockDiag_conn_blockDiagonal__7f50caa3ef19
-- name    : P2M_GlobalTheory_ChTwoBlockDiag_conn_blockDiagonal__7f50caa3ef19
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:42.506263+00:00
-- url     : https://prove2.me/theorems/68607082-4734-483f-8c25-b7ba9b9770da
-- title:
--   P2 M Global Theory Ch Two Block Diag conn block Diagonal  7f50caa3ef19: P2 M Global Theory Ch Two Block Diag conn block Diagonal  7f50caa3ef19
-- statement:
--   The P2 M Global Theory Ch Two Block Diag conn block Diagonal  7f50caa3ef19 construction uses the P2 M Global Theory Ch Two Block Diag conn block Diagonal  7f50caa3ef19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L40-L47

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

theorem P2M_GlobalTheory_ChTwoBlockDiag_conn_blockDiagonal__7f50caa3ef19 (H : ∀ τ, E → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ) {z : E}
    (hu : ∀ τ, IsUnit (H τ z).det) (ξ : E) :
    conn (fun x => blockDiagonal' fun τ => H τ x) z ξ =
      blockDiagonal' fun τ => conn (H τ) z ξ := by sorry

alias «GlobalTheory».«ChTwoBlockDiag».«conn_blockDiagonal'» := P2M_GlobalTheory_ChTwoBlockDiag_conn_blockDiagonal__7f50caa3ef19
