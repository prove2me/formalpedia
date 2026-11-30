-- Prove2me | Theorems.hex_cb.hex_1d.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_fibrePart_join
-- name    : GlobalTheory.TorsionForm.OneVec.Reassemble.fibrePart_join
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:07:54.219559+00:00
-- url     : https://prove2.me/theorems/cb1de409-758f-5dde-b61f-00b73af4fcae
-- title:
--   Reassemble: fibre Part join
-- statement:
--   The Reassemble construction uses the fibre Part join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLambdaPullRhoIdentity.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLambdaPullRhoIdentity.lean#L18-L22

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentity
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.Reassemble

theorem GlobalTheory.TorsionForm.OneVec.Reassemble.fibrePart_join {m g : ℕ} (S : Finset (Fin m)) (Z : Finset (Fin g)) :
    fibrePart (join S Z) = Z := by sorry
