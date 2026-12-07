-- Prove2me | Theorems.hex_69.hex_ee.Thm_GlobalTheory_CxForm_DelForm_delAt_pull_comp
-- name    : GlobalTheory.CxForm.DelForm.delAt_pull_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:29:59.177338+00:00
-- url     : https://prove2.me/theorems/69eef74c-d87a-5168-8876-060d577970c4
-- title:
--   Del Form: del At pull comp
-- statement:
--   The Del Form construction uses the del At pull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasIsFormDel.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasIsFormDel.lean#L27-L40

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_6c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelOperatorAtSumSmulLeibnizStatement
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDifferentialOneFormCompHolomorphicStatement
import Definitions.hex_40.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtReprPullbackHolomorphicFderivStatement
import Definitions.hex_c8.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelPullbackFderivFormEqZeroStatement
import Definitions.hex_92.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelLocReprContDiffOnTargetStatement
import Definitions.hex_72.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDel
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory Filter Topology
open GlobalTheory.HermFrame
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexOrder ContDiff ComplexConjugate
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DelForm
open GlobalTheory.CxForm
variable {n : ℕ}

theorem GlobalTheory.CxForm.DelForm.delAt_pull_comp {φ : V n → V n} {v : V n} (hφ : ContDiffAt ℂ 2 φ v) {β : V n → Alt n}
    (hβ : ∀ S, DifferentiableAt ℝ (fun u => (bas n).repr (β u) S) (φ v)) :
    delAt (fun w => pull (fderiv ℂ φ w) (β (φ w))) v = pull (fderiv ℂ φ v) (delAt β (φ v)) := by sorry
