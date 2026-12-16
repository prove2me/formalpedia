-- Prove2me | Theorems.hex_c4.hex_40.Thm_RadoSquare_rigidity
-- name    : RadoSquare.rigidity
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-16T01:52:54.863952+00:00
-- url     : https://prove2.me/theorems/c440f731-b0c7-5938-b1f6-b6f1836f4583
-- title:
--   Rigidity of two-colorings just below the Rado square threshold
-- statement:
--   Let $b\ge 4$ be an integer. Suppose a two-coloring of $1,\ldots,b^2-1$ has no monochromatic solution to $x+by=bz$ with pairwise distinct entries. All of $b,2b,\ldots,(b-1)b$ then have the same color, and both $1$ and $b+1$ have the other color.
--
--   This is [Lemma 5 of Towell’s perfect-square paper, v3](https://doi.org/10.5281/zenodo.20636185). The coloring in Lean extends to all natural numbers and only its values in the interval are tested. The conclusion leaves the other nonmultiples unspecified. Formalized with substantial OpenAI Codex assistance.
-- source:
--   Alexander Richard Towell, The Perfect Square Law for Distinct-Variable Rado Numbers, v3, Lemma 5 (p. 4), Proposition 7, Lemma 8, Proposition 9, Lemmas 11–13 and Proposition 14 (pp. 5–9), https://doi.org/10.5281/zenodo.20636185 (CC BY 4.0). Lean formalization and unified induction with OpenAI Codex assistance.

import Mathlib

theorem RadoSquare.rigidity (b : ℕ) (hb : 4 ≤ b) (c : ℕ → Bool)
    (h : ¬ ∃ x y z : ℕ, x ∈ Set.Ico 1 (b ^ 2) ∧ y ∈ Set.Ico 1 (b ^ 2) ∧
      z ∈ Set.Ico 1 (b ^ 2) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x + b * y = b * z ∧ c x = c y ∧ c y = c z) :
    (∀ i : ℕ, 1 ≤ i → i < b → c (i * b) = c b) ∧
    c 1 = (!(c b)) ∧ c (b + 1) = (!(c b)) := by sorry
