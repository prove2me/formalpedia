-- Prove2me | Theorems.hex_5f.hex_a7.Thm_Sublemma_MO_mo_164983
-- name    : Sublemma.MO.mo_164983
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:45.635261+00:00
-- url     : https://prove2.me/theorems/5fa77d69-94c9-50fe-ae98-5c559d5d04e4
-- title:
--   The two possible group types of order four
-- statement:
--   Every group of order four is either cyclic or a Klein four-group, and the two possibilities are mutually exclusive.
-- source:
--   https://mathoverflow.net/questions/164983

import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_164983 : ∀ {G : Type*} [Group G] [Finite G] (_h : Nat.card G = 4),
    (IsCyclic G ∨ IsKleinFour G) ∧ ¬(IsCyclic G ∧ IsKleinFour G) := by sorry
end Sublemma.MO
