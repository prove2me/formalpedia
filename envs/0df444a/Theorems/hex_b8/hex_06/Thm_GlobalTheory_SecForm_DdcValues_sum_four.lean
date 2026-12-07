-- Prove2me | Theorems.hex_b8.hex_06.Thm_GlobalTheory_SecForm_DdcValues_sum_four
-- name    : GlobalTheory.SecForm.DdcValues.sum_four
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:22:10.452491+00:00
-- url     : https://prove2.me/theorems/b806e6f8-94f8-52b8-bba4-3f575833fba0
-- title:
--   Ddc Values: sum four
-- statement:
--   The Ddc Values construction uses the sum four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEq.lean#L60-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEq.lean#L60-L85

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

theorem GlobalTheory.SecForm.DdcValues.sum_four (D : Fin n → Fin n → Fin n → Fin n → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (D a b c d + D c d a b - D a d c b - D c b a d) • (sym (a, b) * sym (c, d)) =
      (4 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, D a b c d • (sym (a, b) * sym (c, d)) := by sorry
