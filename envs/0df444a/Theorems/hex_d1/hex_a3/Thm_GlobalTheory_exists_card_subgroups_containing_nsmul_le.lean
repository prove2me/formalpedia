-- Prove2me | Theorems.hex_d1.hex_a3.Thm_GlobalTheory_exists_card_subgroups_containing_nsmul_le
-- name    : GlobalTheory.exists_card_subgroups_containing_nsmul_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:42.310415+00:00
-- url     : https://prove2.me/theorems/d1a3c231-6dc8-43a8-a061-564c6204cd5b
-- title:
--   Global Theory: exists card subgroups containing nsmul le
-- statement:
--   The Global Theory construction uses the exists card subgroups containing nsmul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedCountFiniteIndexSubgroups.lean#L29-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedCountFiniteIndexSubgroups.lean#L29-L80

import Mathlib
import Definitions.hex_3c.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_card_subgroups_containing_nsmul_le (A : Type) [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ c : ℕ, ∀ M : ℕ, 0 < M →
      ∃ T : Finset (AddSubgroup A), T.card ≤ M ^ c ∧
        ∀ H : AddSubgroup A, (∀ x : A, M • x ∈ H) → H ∈ T := by sorry
