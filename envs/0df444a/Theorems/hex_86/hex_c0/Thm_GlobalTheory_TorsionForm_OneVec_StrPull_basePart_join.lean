-- Prove2me | Theorems.hex_86.hex_c0.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_basePart_join
-- name    : GlobalTheory.TorsionForm.OneVec.StrPull.basePart_join
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:07:47.573616+00:00
-- url     : https://prove2.me/theorems/86c03a79-e7be-550f-bf1f-0c9332889182
-- title:
--   Str Pull: base Part join
-- statement:
--   The Str Pull construction uses the base Part join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrPullOperatorEq.lean#L37-L39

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

theorem GlobalTheory.TorsionForm.OneVec.StrPull.basePart_join {m g : ℕ} (S : Finset (Fin m)) (I : Finset (Fin g)) :
    basePart (join S I) = S := by sorry
