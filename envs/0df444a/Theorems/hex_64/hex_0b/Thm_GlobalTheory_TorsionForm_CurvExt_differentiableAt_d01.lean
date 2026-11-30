-- Prove2me | Theorems.hex_64.hex_0b.Thm_GlobalTheory_TorsionForm_CurvExt_differentiableAt_d01
-- name    : GlobalTheory.TorsionForm.CurvExt.differentiableAt_d01
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:35:32.643976+00:00
-- url     : https://prove2.me/theorems/640b7b1b-72c4-40ea-8927-d7f7c03794df
-- title:
--   Curv Ext: differentiable At d01
-- statement:
--   The Curv Ext construction uses the differentiable At d01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnSquarePeriodFunction.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnSquarePeriodFunction.lean#L60-L68

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_ea.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecompositionStatement
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibnizStatement
import Definitions.hex_26.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticommStatement
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZeroStatement
import Definitions.hex_d6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnStatement
import Definitions.hex_3a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunction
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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.CurvExt
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.CurvExt.differentiableAt_d01 {φ : E → ℂ} {b : E} (hφ : ContDiffAt ℝ 2 φ b) (v : E) :
    DifferentiableAt ℝ (fun b' => d01 φ b' v) b := by sorry
