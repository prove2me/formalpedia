-- Prove2me | Theorems.hex_9e.hex_86.Thm_P2M_GlobalTheory_SecForm_ChernTwo_four_swap__014edfbb594a
-- name    : P2M_GlobalTheory_SecForm_ChernTwo_four_swap__014edfbb594a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:21:13.210978+00:00
-- url     : https://prove2.me/theorems/9e86c734-d6d0-5549-bbd4-a9dd57cfc239
-- title:
--   P2 M Global Theory Sec Form Chern Two four swap  014edfbb594a: P2 M Global Theory Sec Form Chern Two four swap  014edfbb594a
-- statement:
--   The P2 M Global Theory Sec Form Chern Two four swap  014edfbb594a construction uses the P2 M Global Theory Sec Form Chern Two four swap  014edfbb594a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEq.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernAtTwoEq.lean#L43-L49

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_b1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtTwoEq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.ChernTwo
variable {n : ℕ}

theorem P2M_GlobalTheory_SecForm_ChernTwo_four_swap__014edfbb594a (f : Fin n → Fin n → Fin n → Fin n → ℂ) : four (fun a b c d => f a d c b) = -four f := by sorry

alias «GlobalTheory».«SecForm».«ChernTwo».«four_swap'» := P2M_GlobalTheory_SecForm_ChernTwo_four_swap__014edfbb594a
