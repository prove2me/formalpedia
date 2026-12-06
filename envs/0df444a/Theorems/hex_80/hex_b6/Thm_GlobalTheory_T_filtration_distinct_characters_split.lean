-- Prove2me | Theorems.hex_80.hex_b6.Thm_GlobalTheory_T_filtration_distinct_characters_split
-- name    : GlobalTheory.T.filtration_distinct_characters_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:31:42.233068+00:00
-- url     : https://prove2.me/theorems/80b6341d-8364-50cc-b667-7925014dcabb
-- title:
--   T: filtration distinct characters split
-- statement:
--   The T construction uses the filtration distinct characters split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationDistinctCharactersSplitStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationDistinctCharactersSplitStatement.lean#L7-L12

import Mathlib
import Definitions.hex_bb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationDistinctCharactersSplit
import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_83.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationDistinctCharactersSplitStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.filtration_distinct_characters_split : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [CommMonoid G] (ρ : G →* Module.End ℂ V)
    (M : ℕ) (S : Fin (M + 1) → Submodule ℂ V) (c : Fin M → G → ℂ), Monotone S → S 0 = ⊥ →
    (∀ t : Fin M, ∀ v ∈ S t.succ, ∀ g, ρ g v - c t g • v ∈ S t.castSucc) →
    (∀ s t, s ≠ t → ∃ g, c s g ≠ c t g) →
    ∀ v ∈ S (Fin.last M), ∃ w : Fin M → V, v = ∑ t, w t ∧ ∀ t g, ρ g (w t) = c t g • w t := by sorry
