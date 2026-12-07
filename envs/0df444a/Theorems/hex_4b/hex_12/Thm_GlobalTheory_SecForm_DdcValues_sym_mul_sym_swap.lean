-- Prove2me | Theorems.hex_4b.hex_12.Thm_GlobalTheory_SecForm_DdcValues_sym_mul_sym_swap
-- name    : GlobalTheory.SecForm.DdcValues.sym_mul_sym_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:22:06.084689+00:00
-- url     : https://prove2.me/theorems/4b12f6e6-1a4d-5c0a-bb91-ba5ccffa7394
-- title:
--   Ddc Values: sym mul sym swap
-- statement:
--   The Ddc Values construction uses the sym mul sym swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEq.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEq.lean#L48-L58

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.DdcValues
variable {n : ℕ}

theorem GlobalTheory.SecForm.DdcValues.sym_mul_sym_swap (a b c d : Fin n) : sym (a, b) * sym (c, d) = -(sym (a, d) * sym (c, b)) := by sorry
