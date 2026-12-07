-- Prove2me | Theorems.hex_85.hex_90.Thm_P2M_GlobalTheory_CxForm_FormMul_exists___mul_f9de1094147f
-- name    : P2M_GlobalTheory_CxForm_FormMul_exists___mul_f9de1094147f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:18:31.580665+00:00
-- url     : https://prove2.me/theorems/8590e319-6db8-5cd5-b33f-233a3a416307
-- title:
--   P2 M Global Theory Cx Form Form Mul exists   mul f9de1094147f: P2 M Global Theory Cx Form Form Mul exists   mul f9de1094147f
-- statement:
--   The P2 M Global Theory Cx Form Form Mul exists   mul f9de1094147f construction uses the P2 M Global Theory Cx Form Form Mul exists   mul f9de1094147f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFormsMulClosed.lean#L56-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFormsMulClosed.lean#L56-L68

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.FormMul
variable {n : ℕ}

theorem P2M_GlobalTheory_CxForm_FormMul_exists___mul_f9de1094147f (y : Alt n) : ∃ y' : Alt n, ∀ m, ExteriorAlgebra.ι ℂ m * y = y' * ExteriorAlgebra.ι ℂ m := by sorry

alias «GlobalTheory».«CxForm».«FormMul».«exists_ι_mul» := P2M_GlobalTheory_CxForm_FormMul_exists___mul_f9de1094147f
