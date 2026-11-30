-- Prove2me | Theorems.hex_9b.hex_cd.Thm_GlobalTheory_TorsionForm_OneVec_card_pair_castAdd_natAdd
-- name    : GlobalTheory.TorsionForm.OneVec.card_pair_castAdd_natAdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:10:01.02513+00:00
-- url     : https://prove2.me/theorems/9bcd86f9-c997-5f0f-9d2f-601de2cda3bc
-- title:
--   One Vec: card pair cast Add nat Add
-- statement:
--   The One Vec construction uses the card pair cast Add nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PhiPullBaseComm.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PhiPullBaseComm.lean#L12-L18

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_66.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiPullBaseComm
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec

theorem GlobalTheory.TorsionForm.OneVec.card_pair_castAdd_natAdd {n : ℕ} (i k : Fin n) :
    ({i.castAdd n, k.natAdd n} : Finset (Fin (n + n))).card = 2 := by sorry
