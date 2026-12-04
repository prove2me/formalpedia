-- Prove2me | Theorems.hex_bb.hex_97.Thm_LefebvreLemmas_alg_odd_order_unique_sqrt
-- name    : LefebvreLemmas.alg_odd_order_unique_sqrt
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.49633+00:00
-- url     : https://prove2.me/theorems/bb97d4a5-8802-5ec0-9665-5c31c459513f
-- title:
--   Odd order unique sqrt
-- statement:
--   In a finite group $G$ of odd order every element has a unique square root: for each $g \in G$
--   there is exactly one $h \in G$ with $h^2 = g$, namely $h = g^{(|G|+1)/2}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard group-theory exercise: squaring is a bijection in a group of odd order).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_odd_order_unique_sqrt {G : Type*} [Group G] [Fintype G] (hG : Odd (Fintype.card G)) (g : G) :
    ∃! h : G, h ^ 2 = g := by sorry
end LefebvreLemmas
