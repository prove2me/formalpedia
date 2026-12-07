-- Prove2me | Theorems.hex_98.hex_2c.Thm_GlobalTheory_SecForm_sym_mul_sym_swap
-- name    : GlobalTheory.SecForm.sym_mul_sym_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:21:12.119895+00:00
-- url     : https://prove2.me/theorems/982c48c5-08f5-5137-85dc-a2ff9e1fb7d4
-- title:
--   Sec Form: sym mul sym swap
-- statement:
--   The Sec Form construction uses the sym mul sym swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfValuesMulOfValues.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfValuesMulOfValues.lean#L28-L34

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfValuesMulOfValues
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
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm

theorem GlobalTheory.SecForm.sym_mul_sym_swap {n : ℕ} (a b c d : Fin n) :
    (sym (a, b) * sym (c, d) : Ev n) = -(sym (a, d) * sym (c, b)) := by sorry
