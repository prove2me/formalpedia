-- Prove2me | Theorems.hex_86.hex_5d.Thm_RadoSquare_lower_coloring
-- name    : RadoSquare.lower_coloring
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-16T01:41:33.247462+00:00
-- url     : https://prove2.me/theorems/865dc76c-f2cc-5280-91dc-dc55230a9560
-- title:
--   The divisibility coloring below the square threshold for x + by = bz
-- statement:
--   Let $b$ be an integer with $b\ge 4$. Color the positive integers below $b^2$ in two colors, giving one color to the multiples of $b$ and the other to the remaining integers. Then there is no monochromatic solution to $x+by=bz$ with $x,y,z$ pairwise distinct in this interval.
--
--   This is the explicit witness in Theorem 3 of [Alexander Richard Towell’s perfect-square paper, v3](https://doi.org/10.5281/zenodo.20636185), pp. 3–4. The Lean coloring is total on the natural numbers. Only its restriction to the indicated interval is tested. Formalization with substantial assistance from OpenAI Codex.
-- source:
--   Alexander Richard Towell, The Perfect Square Law for Distinct-Variable Rado Numbers, v3, Definition 1 and Theorem 3, pp. 3–4, https://doi.org/10.5281/zenodo.20636185 (CC BY 4.0). See also Chang, De Loera and Wesley, Rado Numbers and SAT Computations, Lemma 4.1, p. 10, https://arxiv.org/pdf/2210.03262#page=10 . Lean formalization with OpenAI Codex assistance.

import Mathlib

theorem RadoSquare.lower_coloring (b : ℕ) (hb : 4 ≤ b) :
    let c : ℕ → Bool := fun i => if b ∣ i then false else true
    ¬ ∃ x y z : ℕ, x ∈ Set.Ico 1 (b ^ 2) ∧ y ∈ Set.Ico 1 (b ^ 2) ∧
      z ∈ Set.Ico 1 (b ^ 2) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x + b * y = b * z ∧ c x = c y ∧ c y = c z := by sorry
