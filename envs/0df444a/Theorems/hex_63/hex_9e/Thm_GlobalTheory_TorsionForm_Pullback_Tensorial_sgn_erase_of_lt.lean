-- Prove2me | Theorems.hex_63.hex_9e.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_sgn_erase_of_lt
-- name    : GlobalTheory.TorsionForm.Pullback.Tensorial.sgn_erase_of_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:28.972577+00:00
-- url     : https://prove2.me/theorems/639ebbb7-9159-4c32-83ef-6a03ec1f0c9f
-- title:
--   Tensorial: sgn erase of lt
-- statement:
--   The Tensorial construction uses the sgn erase of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L14-L22

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial

theorem GlobalTheory.TorsionForm.Pullback.Tensorial.sgn_erase_of_lt {m : ℕ} {i j : Fin m} {S : Finset (Fin m)} (hi : i ∈ S) (h : i < j) :
    sgn j (S.erase i) = -sgn j S := by sorry
