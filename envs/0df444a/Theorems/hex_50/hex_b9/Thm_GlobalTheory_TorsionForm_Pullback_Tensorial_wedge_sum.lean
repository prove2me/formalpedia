-- Prove2me | Theorems.hex_50.hex_b9.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_wedge_sum
-- name    : GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:41:38.439261+00:00
-- url     : https://prove2.me/theorems/50b9bb51-7836-4ab1-a2f7-ad3fdc485b04
-- title:
--   Tensorial: wedge sum
-- statement:
--   The Tensorial construction uses the wedge sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorialFormPullbackSplit.lean#L50-L52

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

theorem GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_sum {m : ℕ} {ι : Type} (s : Finset ι) (i : Fin m) (f : ι → Ext m) :
    wedge i (∑ x ∈ s, f x) = ∑ x ∈ s, wedge i (f x) := by sorry
