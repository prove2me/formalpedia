-- Prove2me | Theorems.hex_4c.hex_73.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_pullFull_join
-- name    : GlobalTheory.TorsionForm.OneVec.StrPull.pullFull_join
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:09:39.54011+00:00
-- url     : https://prove2.me/theorems/4c73602e-e5bc-4ac8-b4c6-0d2cb03ded27
-- title:
--   Str Pull: pull Full join
-- statement:
--   The Str Pull construction uses the pull Full join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L93-L96

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.StrPull

theorem GlobalTheory.TorsionForm.OneVec.StrPull.pullFull_join {n g : ℕ} (a : Fin n → ℂ) (y : Ext (n + n + g)) (S : Finset (Fin (1 + 1)))
    (I : Finset (Fin g)) :
    pullFull a y (join S I) = pullBase a (fun S' => y (join S' I)) S := by sorry
