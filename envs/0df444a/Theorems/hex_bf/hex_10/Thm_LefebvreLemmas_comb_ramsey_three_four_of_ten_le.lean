-- Prove2me | Theorems.hex_bf.hex_10.Thm_LefebvreLemmas_comb_ramsey_three_four_of_ten_le
-- name    : LefebvreLemmas.comb_ramsey_three_four_of_ten_le
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:03.75483+00:00
-- url     : https://prove2.me/theorems/bf106004-d34c-5b96-90a1-1f7c60ba2b17
-- title:
--   Ramsey three four upper
-- statement:
--   For $n\ge 10$, every simple graph $G$ on $n$ vertices contains a triangle or $\overline G$ contains $K_4$; that is, $R(3,4)\le 10$, via $R(3,4)\le R(2,4)+R(3,3)$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore
--   Classical: weaker than R(3,4) = 9, Greenwood and Gleason, Combinatorial relations and chromatic graphs, Canad. J. Math. 7 (1955).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_ramsey_three_four_of_ten_le (n : ℕ) (hn : 10 ≤ n) (G : SimpleGraph (Fin n)) :
    ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 4 := by sorry
end LefebvreLemmas
