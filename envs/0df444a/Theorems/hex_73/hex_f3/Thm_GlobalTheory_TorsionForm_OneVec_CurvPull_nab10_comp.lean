-- Prove2me | Theorems.hex_73.hex_f3.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_nab10_comp
-- name    : GlobalTheory.TorsionForm.OneVec.CurvPull.nab10_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:24:39.334909+00:00
-- url     : https://prove2.me/theorems/73f3bd67-bc2b-5577-bf6b-c6964a16a7a3
-- title:
--   Curv Pull: nab10 comp
-- statement:
--   The Curv Pull construction uses the nab10 comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L108-L111

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.CurvPull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.OneVec.CurvPull.nab10_comp {m m' : ℕ} (h : Pt E g → ℝ) (L : Ext (m + m + g) →L[ℂ] Ext (m' + m' + g))
    (s : Pt E g → Ext (m + m + g)) (P v : Pt E g) (hs : DifferentiableAt ℝ s P) :
    pointDifference h (fun Q => L (s Q)) P v = L (pointDifference h s P v) := by sorry
