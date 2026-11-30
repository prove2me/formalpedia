-- Prove2me | Theorems.hex_8c.hex_78.Thm_P2M_GlobalTheory_ChTwoBlockDiag_mdel_blockDiagonal__cd2a57b48dd8
-- name    : P2M_GlobalTheory_ChTwoBlockDiag_mdel_blockDiagonal__cd2a57b48dd8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:25:33.259346+00:00
-- url     : https://prove2.me/theorems/8c78584b-271a-4b4f-9db0-275f61fa5268
-- title:
--   P2 M Global Theory Ch Two Block Diag mdel block Diagonal  cd2a57b48dd8: P2 M Global Theory Ch Two Block Diag mdel block Diagonal  cd2a57b48dd8
-- statement:
--   The P2 M Global Theory Ch Two Block Diag mdel block Diagonal  cd2a57b48dd8 construction uses the P2 M Global Theory Ch Two Block Diag mdel block Diagonal  cd2a57b48dd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L11-L18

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

theorem P2M_GlobalTheory_ChTwoBlockDiag_mdel_blockDiagonal__cd2a57b48dd8 (A : ∀ τ, E → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ) (z ξ : E) :
    mdel (fun x => blockDiagonal' fun τ => A τ x) z ξ =
      blockDiagonal' fun τ => mdel (A τ) z ξ := by sorry

alias «GlobalTheory».«ChTwoBlockDiag».«mdel_blockDiagonal'» := P2M_GlobalTheory_ChTwoBlockDiag_mdel_blockDiagonal__cd2a57b48dd8
