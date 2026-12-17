-- Prove2me | Theorems.hex_b2.hex_b3.Thm_GlobalTheory_BlockChTwoSum_chTwo_submatrix_equiv
-- name    : GlobalTheory.BlockChTwoSum.chTwo_submatrix_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:58:38.074548+00:00
-- url     : https://prove2.me/theorems/b2b3d25b-6aa9-5895-ab06-68ec032b5ae7
-- title:
--   Block Ch Two Sum: ch Two submatrix equiv
-- statement:
--   The Block Ch Two Sum construction uses the ch Two submatrix equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockCurvaturePeriodFormula.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockCurvaturePeriodFormula.lean#L21-L26

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoInvOfIsSymm
import Definitions.hex_4a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSumStatement
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZeroStatement
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFderiv
import Definitions.hex_a7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCurvaturePeriodFormula
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.BlockChTwoSum
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.BlockChTwoSum.chTwo_submatrix_equiv {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (K : E → Matrix n n ℂ) (e : m ≃ n) (z ξ₁ η₁ ξ₂ η₂ : E) :
    chTwo (fun x => (K x).submatrix e e) z ξ₁ η₁ ξ₂ η₂ = chTwo K z ξ₁ η₁ ξ₂ η₂ := by sorry
