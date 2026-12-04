-- Prove2me | Theorems.hex_64.hex_59.Thm_LefebvreLemmas_comb_four_mul_card_edgeFinset_le_sq_of_two_coloring
-- name    : LefebvreLemmas.comb_four_mul_card_edgeFinset_le_sq_of_two_coloring
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:03.009065+00:00
-- url     : https://prove2.me/theorems/645992db-2740-5e45-bd19-105dc0f509cd
-- title:
--   Bipartite edges le
-- statement:
--   If a simple graph $G$ on $n$ vertices admits a proper $2$-colouring (i.e. is bipartite), then $4|E(G)| \le n^2$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_four_mul_card_edgeFinset_le_sq_of_two_coloring (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (col : Fin n → Bool)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    4 * G.edgeFinset.card ≤ n ^ 2 := by sorry
end LefebvreLemmas
