-- Prove2me | Theorems.hex_91.hex_b3.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_mem_join_castAdd
-- name    : GlobalTheory.TorsionForm.OneVec.StrPull.mem_join_castAdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:07:47.812922+00:00
-- url     : https://prove2.me/theorems/91b36a06-84ae-56ba-8474-fbbe38a9c794
-- title:
--   Str Pull: mem join cast Add
-- statement:
--   The Str Pull construction uses the mem join cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L11-L22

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

theorem GlobalTheory.TorsionForm.OneVec.StrPull.mem_join_castAdd {m g : ℕ} (S : Finset (Fin m)) (I : Finset (Fin g)) (i : Fin m) :
    Fin.castAdd g i ∈ join S I ↔ i ∈ S := by sorry
