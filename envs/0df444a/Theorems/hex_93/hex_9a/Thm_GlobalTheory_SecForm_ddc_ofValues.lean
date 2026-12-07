-- Prove2me | Theorems.hex_93.hex_9a.Thm_GlobalTheory_SecForm_ddc_ofValues
-- name    : GlobalTheory.SecForm.ddc_ofValues
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:22:10.291755+00:00
-- url     : https://prove2.me/theorems/939a21b9-5b63-52d7-bad6-27a4e2644eec
-- title:
--   Sec Form: ddc of Values
-- statement:
--   The Sec Form construction uses the ddc of Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEq.lean#L93-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEq.lean#L93-L128

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEq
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
open GlobalTheory GlobalTheory.SecForm
open DdcValues

theorem GlobalTheory.SecForm.ddc_ofValues {n : ℕ} (α : V n → V n → V n → ℂ) (v : V n)
    (h : ∀ a b, ContDiffAt ℝ 2 (fun x => α x (coordVec a) (coordVec b)) v) :
    kappa • delAt (dbarAt fun x => (ofValues (α x) : Alt n)) v = (ofValuesTwo (ddcForm α v) : Alt n) := by sorry
