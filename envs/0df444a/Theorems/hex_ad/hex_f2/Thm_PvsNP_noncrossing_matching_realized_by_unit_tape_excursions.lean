-- Prove2me | Theorems.hex_ad.hex_f2.Thm_PvsNP_noncrossing_matching_realized_by_unit_tape_excursions
-- name    : PvsNP.noncrossing_matching_realized_by_unit_tape_excursions
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T22:00:27.056964+00:00
-- url     : https://prove2.me/theorems/adf25f5d-a978-578b-874f-8661a370307c
-- title:
--   A nearest-neighbor head realizes every noncrossing chronological matching
-- statement:
--   Let a finite matching have endpoints at nonnegative integer times. Orient each edge $(a,b)$ so that $a<b$. Assume there are no edges $(a,c)$ and $(b,d)$ with $a<b<c<d$.
--
--   Then there is a path $p:\mathbb N\to\mathbb Z$ moving by at most one per step such that for every matched edge $(a,b)$, $p(a)=p(b)$ and $p(t)>p(a)$ whenever $a<t<b$. Thus each matched edge is a rightward excursion between consecutive visits to the same site. The path may have additional consecutive visits.
-- source:
--   Bernhart and Kainen, The book thickness of a graph (1979), https://doi.org/10.1016/0095-8956(79)90021-2, for chronological noncrossing pages. The realization by tape motion is the construction presented here.

import Mathlib

open scoped BigOperators

set_option autoImplicit false

theorem PvsNP.noncrossing_matching_realized_by_unit_tape_excursions (arcs : Finset (ℕ × ℕ))
    (forward : ∀ e ∈ arcs, e.1 < e.2)
    (distinct : ∀ a ∈ arcs, ∀ b ∈ arcs, a ≠ b →
      a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2)
    (noncrossing : ∀ a ∈ arcs, ∀ b ∈ arcs,
      a.1 < b.1 → b.1 < a.2 → a.2 < b.2 → False) :
    ∃ p : ℕ → ℤ, (∀ t, p t - 1 ≤ p (t+1) ∧ p (t+1) ≤ p t + 1) ∧
      ∀ e ∈ arcs, p e.1 = p e.2 ∧ ∀ t, e.1 < t → t < e.2 → p e.1 < p t := by sorry
