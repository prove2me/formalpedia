-- Prove2me | Theorems.hex_68.hex_4a.Thm_LefebvreLemmas_comb_exists_ne_degree_eq
-- name    : LefebvreLemmas.comb_exists_ne_degree_eq
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:24.599487+00:00
-- url     : https://prove2.me/theorems/684ab6ad-9bf3-5421-a66b-d2af07578e36
-- title:
--   Same degree pair
-- statement:
--   Every simple graph with $n \ge 2$ vertices has two distinct vertices of the same degree.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_exists_ne_degree_eq (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ u v, u ≠ v ∧ G.degree u = G.degree v := by sorry
end LefebvreLemmas
