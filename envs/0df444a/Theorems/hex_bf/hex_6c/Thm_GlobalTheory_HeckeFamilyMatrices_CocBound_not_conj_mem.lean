-- Prove2me | Theorems.hex_bf.hex_6c.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_not_conj_mem
-- name    : GlobalTheory.HeckeFamilyMatrices.CocBound.not_conj_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:35:31.404136+00:00
-- url     : https://prove2.me/theorems/bf6c3ef8-d7de-594a-910f-a812a73d6ca8
-- title:
--   Coc Bound: not conj mem
-- statement:
--   The Coc Bound construction uses the not conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankEichlerShimuraCocyclesLeGamma1.lean#L113-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankEichlerShimuraCocyclesLeGamma1.lean#L113-L117

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocyclesAddTwistedInvariantLeExtensionStatement
import Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocycleExtensionLeOrderThreeRelationAddStatement
import Definitions.hex_98.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankOrderThreeRelationAddTwistedInvariantLeStatement
import Definitions.hex_56.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankTwistedLeftInvariantMulOfFreeActionStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCocyclesLeGamma1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial
open scoped MatrixGroups
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CocBound

theorem GlobalTheory.HeckeFamilyMatrices.CocBound.not_conj_mem (N : ℕ) (hN : 5 ≤ N) (x g : SL(2, ℤ)) (h1 : -2 ≤ (mat g).trace) (h2 : (mat g).trace < 2) :
    x * g * x⁻¹ ∉ CongruenceSubgroup.Gamma1 N := by sorry
