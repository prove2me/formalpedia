-- Prove2me | Theorems.hex_6b.hex_dd.Thm_P2M_GlobalTheory_ChTwoBlockDiag_curv_blockDiagonal__0b7503f8ef53
-- name    : P2M_GlobalTheory_ChTwoBlockDiag_curv_blockDiagonal__0b7503f8ef53
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:30.073615+00:00
-- url     : https://prove2.me/theorems/6bdd596a-c990-5832-913c-21508b4a1e39
-- title:
--   P2 M Global Theory Ch Two Block Diag curv block Diagonal  0b7503f8ef53: P2 M Global Theory Ch Two Block Diag curv block Diagonal  0b7503f8ef53
-- statement:
--   The P2 M Global Theory Ch Two Block Diag curv block Diagonal  0b7503f8ef53 construction uses the P2 M Global Theory Ch Two Block Diag curv block Diagonal  0b7503f8ef53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L49-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoBlockDiagonalSum.lean#L49-L59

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

theorem P2M_GlobalTheory_ChTwoBlockDiag_curv_blockDiagonal__0b7503f8ef53 {H : ∀ τ, E → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ} {z : E}
    (h : ∀ τ, MContDiffAt 2 (H τ) z) (hu : ∀ τ, IsUnit (H τ z).det) (ξ η : E) :
    curv (fun x => blockDiagonal' fun τ => H τ x) z ξ η =
      blockDiagonal' fun τ => curv (H τ) z ξ η := by sorry

alias «GlobalTheory».«ChTwoBlockDiag».«curv_blockDiagonal'» := P2M_GlobalTheory_ChTwoBlockDiag_curv_blockDiagonal__0b7503f8ef53
