-- Prove2me | Theorems.hex_a9.hex_2b.Thm_UpperTheory_V_KT_cardsub
-- name    : UpperTheory.V.KT.cardsub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:19:36.304836+00:00
-- url     : https://prove2.me/theorems/a92babc9-4c22-42bc-8a4a-423ccf63d06a
-- title:
--   KT: cardsub
-- statement:
--   The KT construction uses the cardsub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Cardsub.lean#L6-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Cardsub.lean#L6-L36

import Mathlib
import Definitions.hex_9e.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cardsub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder

theorem UpperTheory.V.KT.cardsub :
    ∀ (α : Type) (S : Set α) (k : ℕ), S.Finite →
    {M : Finset α | (↑M : Set α) ⊆ S ∧ M.card ≤ k}.Finite ∧
      {M : Finset α | (↑M : Set α) ⊆ S ∧ M.card ≤ k}.ncard ≤ (S.ncard + 1) ^ k := by sorry
