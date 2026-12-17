-- Prove2me | Theorems.hex_b8.hex_f7.Thm_Sublemma_MO_mo_426829
-- name    : Sublemma.MO.mo_426829
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:00:44.130631+00:00
-- url     : https://prove2.me/theorems/b8f73ebf-d2f9-5033-b8a0-a12d9a88622c
-- title:
--   Sublemma.MO.mo_426829
-- statement:
--   Sublemma.MO.mo_426829
-- source:
--   https://mathoverflow.net/questions/426829

import Mathlib
import Definitions.hex_3b.hex_47.Def_Sublemma_Rem_mo_426829

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_426829 :
    ∀ {A B : Type*} (f : A → B),
      (∀ (S : Set A) (T : Set B), Set.image f S ⊆ T ↔ S ⊆ Set.preimage f T) ∧
      (∀ (T : Set B) (S : Set A), Set.preimage f T ⊆ S ↔ T ⊆ fStar f S) := by sorry
end Sublemma.MO
