-- Prove2me | Theorems.hex_9a.hex_aa.Thm_LefebvreLemmas_alg_large_subgroup_eq_top
-- name    : LefebvreLemmas.alg_large_subgroup_eq_top
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.072506+00:00
-- url     : https://prove2.me/theorems/9aaa14a3-7cd8-5991-88ce-a83c4c43cf93
-- title:
--   Large subgroup eq top
-- statement:
--   Let $G$ be a finite group and $H \le G$ a subgroup with $|H| > |G|/2$. Then $H = G$.
--   (By Lagrange, $|G| = |H|\,[G:H]$, and a proper subgroup has index at least $2$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (consequence of Lagrange's theorem; standard exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_large_subgroup_eq_top {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hH : Nat.card G < 2 * Nat.card H) :
    H = ⊤ := by sorry
end LefebvreLemmas
