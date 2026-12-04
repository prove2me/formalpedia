-- Prove2me | Theorems.hex_65.hex_99.Thm_LefebvreLemmas_alg_index_two_contains_odd_order
-- name    : LefebvreLemmas.alg_index_two_contains_odd_order
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:26.638482+00:00
-- url     : https://prove2.me/theorems/65998cb0-b1c8-5cc7-9492-1f993b05f76e
-- title:
--   Index two contains odd order
-- statement:
--   Let $H$ be a subgroup of index $2$ in a group $G$. Every element $g \in G$ of finite odd order lies
--   in $H$. (Squares lie in $H$, so $g^{2j} \in H$; if $g \notin H$ then $g^{2j+1} = 1 \notin H$, absurd.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard group-theory exercise on subgroups of index 2).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_index_two_contains_odd_order {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2) (g : G)
    (hg : Odd (orderOf g)) : g ∈ H := by sorry
end LefebvreLemmas
