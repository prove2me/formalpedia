-- Prove2me | Theorems.hex_bf.hex_7d.Thm_GlobalTheory_SecForm_DdcLoc_del_del_comm
-- name    : GlobalTheory.SecForm.DdcLoc.del_del_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:41:58.088483+00:00
-- url     : https://prove2.me/theorems/bf7d4afa-cfa0-57f2-8744-a0a587234ec5
-- title:
--   Ddc Loc: del del comm
-- statement:
--   The Ddc Loc construction uses the del del comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcFormLocFormChernFormula.lean#L23-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcFormLocFormChernFormula.lean#L23-L40

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_69.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatement
import Definitions.hex_cb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcFormLocFormChernFormula
import Theorems.hex_ba.hex_f7.Thm_GlobalTheory_HermFrame_del_del_comm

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
noncomputable section
open GlobalTheory GlobalTheory.SecForm GlobalTheory.SecForm.DdcLoc
open Complex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {z : E}

theorem GlobalTheory.SecForm.DdcLoc.del_del_comm {u : E → ℂ} (hu : ContDiffAt ℝ 2 u z) (v w : E) :
    del (fun x => del u x v) z w = del (fun x => del u x w) z v := by sorry
