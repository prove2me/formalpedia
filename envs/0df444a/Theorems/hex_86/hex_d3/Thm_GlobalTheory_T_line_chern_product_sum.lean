-- Prove2me | Theorems.hex_86.hex_d3.Thm_GlobalTheory_T_line_chern_product_sum
-- name    : GlobalTheory.T.line_chern_product_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:11:07.267369+00:00
-- url     : https://prove2.me/theorems/86d36391-9b98-5527-9a4a-2e5ef91e4bf4
-- title:
--   T: line chern product sum
-- statement:
--   The T construction uses the line chern product sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineChernProductSumStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineChernProductSumStatement.lean#L8-L12

import Mathlib
import Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineChernProductSum
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_cc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineChernProductSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.line_chern_product_sum : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (T : Type) [Fintype T] (f : T → E → ℝ) (y : E),
    (∀ τ, ContDiffAt ℝ 2 (f τ) y) → (∀ τ, 0 < f τ y) → ∀ ξ η,
      lineChern (fun x => ∏ τ, f τ x) y ξ η = ∑ τ, lineChern (f τ) y ξ η := by sorry
