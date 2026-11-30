-- Prove2me | Theorems.hex_56.hex_35.Thm_GlobalTheory_FockForm_act_of_mem_wtSub
-- name    : GlobalTheory.FockForm.act_of_mem_wtSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:25:10.707382+00:00
-- url     : https://prove2.me/theorems/56355ec5-7ecd-534a-a834-c6ae287acaf2
-- title:
--   Fock Form: act of mem wt Sub
-- statement:
--   The Fock Form construction uses the act of mem wt Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InvariantInnerFormsProportionalWeightLine.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InvariantInnerFormsProportionalWeightLine.lean#L11-L15

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_48.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantInnerFormsProportionalWeightLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
open GlobalTheory GlobalTheory.FockForm

theorem GlobalTheory.FockForm.act_of_mem_wtSub {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {act : Mat p q →ₗ[ℂ] Module.End ℂ V} {μ : Ix p q → ℚ} {x : V} (h : x ∈ wtSub act μ)
    (a : Ix p q) : act (Eab a a) x = ((μ a : ℚ) : ℂ) • x := by sorry
