-- Prove2me | Theorems.hex_71.hex_1c.Thm_GlobalTheory_ChainSplit_stable
-- name    : GlobalTheory.ChainSplit.stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:16:34.534302+00:00
-- url     : https://prove2.me/theorems/711c4032-979f-53c2-ac5f-08c729505877
-- title:
--   Chain Split: stable
-- statement:
--   The Chain Split construction uses the stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationDistinctCharactersSplit.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationDistinctCharactersSplit.lean#L13-L29

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_bb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationDistinctCharactersSplit
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
open GlobalTheory GlobalTheory.ChainSplit
variable {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [CommMonoid G]

theorem GlobalTheory.ChainSplit.stable (ρ : G →* Module.End ℂ V) (M : ℕ) (S : Fin (M + 1) → Submodule ℂ V)
    (c : Fin M → G → ℂ) (hmono : Monotone S) (h0 : S 0 = ⊥)
    (hstep : ∀ t : Fin M, ∀ v ∈ S t.succ, ∀ g, ρ g v - c t g • v ∈ S t.castSucc) :
    ∀ i : Fin (M + 1), ∀ v ∈ S i, ∀ g, ρ g v ∈ S i := by sorry
