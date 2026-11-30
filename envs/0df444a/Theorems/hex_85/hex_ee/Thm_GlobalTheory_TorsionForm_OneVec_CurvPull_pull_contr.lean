-- Prove2me | Theorems.hex_85.hex_ee.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_pull_contr
-- name    : GlobalTheory.TorsionForm.OneVec.CurvPull.pull_contr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:24:56.831546+00:00
-- url     : https://prove2.me/theorems/85ee3702-3d52-5e5f-89c7-1b7aba2941d5
-- title:
--   Curv Pull: pull contr
-- statement:
--   The Curv Pull construction uses the pull contr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L476-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePullbackOneVector.lean#L476-L482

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
variable {g : ℕ}
variable {n : ℕ} (a : Fin n → ℂ) (S : Finset (Fin (1 + 1))) (c : ℂ)

theorem GlobalTheory.TorsionForm.OneVec.CurvPull.pull_contr (k : Fin g) (x : Ext (n + n + g)) :
    contr (dzb 1 k) ((c • (lamL S).comp (pullFullL a)) x) =
      epsS S • (c • (lamL S).comp (pullFullL a)) (contr (dzb n k) x) := by sorry
