-- Prove2me | Theorems.hex_da.hex_6a.Thm_LefebvreLemmas_alg_unique_involution_central
-- name    : LefebvreLemmas.alg_unique_involution_central
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.934061+00:00
-- url     : https://prove2.me/theorems/da6a9845-38b7-5790-9b0b-8a38388cbece
-- title:
--   Unique involution central
-- statement:
--   Let $G$ be a group containing exactly one element $t$ of order $2$. Then $t$ lies in the
--   centre of $G$: $gt = tg$ for every $g \in G$. (Each conjugate $gtg^{-1}$ also has order $2$, hence equals $t$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard group-theory exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_unique_involution_central {G : Type*} [Group G] (t : G) (ht : orderOf t = 2)
    (huniq : ∀ s : G, orderOf s = 2 → s = t) (g : G) : g * t = t * g := by sorry
end LefebvreLemmas
