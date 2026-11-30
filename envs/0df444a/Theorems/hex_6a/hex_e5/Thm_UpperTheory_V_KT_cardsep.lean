-- Prove2me | Theorems.hex_6a.hex_e5.Thm_UpperTheory_V_KT_cardsep
-- name    : UpperTheory.V.KT.cardsep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:58.664105+00:00
-- url     : https://prove2.me/theorems/6ae56259-6027-49bd-8d18-ab235a7af96c
-- title:
--   KT: cardsep
-- statement:
--   The KT construction uses the cardsep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Cardsep.lean#L6-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Cardsep.lean#L6-L36

import Mathlib
import Definitions.hex_0a.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cardsep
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

theorem UpperTheory.V.KT.cardsep :
    ∀ (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] (q : ℕ), q ≠ 0 → ∀ S : Set M,
    (∀ a ∈ S, ∀ b ∈ S, ∀ x : M, a - b = q • x → a = b) → S.Finite ∧ S.ncard ≤ q ^ Module.finrank ℤ M := by sorry
