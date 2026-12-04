-- Prove2me | Theorems.hex_7a.hex_19.Thm_LefebvreLemmas_comb_adj_or_common_neighbor_of_two_mul_degree
-- name    : LefebvreLemmas.comb_adj_or_common_neighbor_of_two_mul_degree
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:03.391665+00:00
-- url     : https://prove2.me/theorems/7a198725-be53-5ade-ba35-7982ed0f3a29
-- title:
--   Diameter two of min degree
-- statement:
--   Let $G$ be a simple graph on $n$ vertices with $2\deg(v)+1 \ge n$ for every vertex $v$. Then any two distinct vertices are adjacent or have a common neighbour; in particular $G$ is connected of diameter at most $2$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_adj_or_common_neighbor_of_two_mul_degree (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, n ≤ 2 * G.degree v + 1) (u w : Fin n) (huw : u ≠ w) :
    G.Adj u w ∨ ∃ x, G.Adj u x ∧ G.Adj x w := by sorry
end LefebvreLemmas
