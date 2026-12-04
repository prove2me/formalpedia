-- Prove2me | Theorems.hex_b6.hex_23.Thm_LefebvreLemmas_alg_union_two_proper_subgroups
-- name    : LefebvreLemmas.alg_union_two_proper_subgroups
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:52.061708+00:00
-- url     : https://prove2.me/theorems/b623336b-6260-5b52-8a59-18e184b9352c
-- title:
--   Union two proper subgroups
-- statement:
--   A group is never the union of two proper subgroups: if $H, K < G$ are proper subgroups, there
--   exists $g \in G$ with $g \notin H$ and $g \notin K$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical group-theory exercise; cf. Scorza's theorem for unions of three subgroups).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_union_two_proper_subgroups {G : Type*} [Group G] (H K : Subgroup G) (hH : H ≠ ⊤) (hK : K ≠ ⊤) :
    ∃ g : G, g ∉ H ∧ g ∉ K := by sorry
end LefebvreLemmas
