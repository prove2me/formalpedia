-- Prove2me | Theorems.hex_64.hex_f4.Thm_CollectiveTreeExploration_Async_Optimality_lazy_reduction
-- name    : CollectiveTreeExploration.Async.Optimality.lazy_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:50.982145+00:00
-- url     : https://prove2.me/theorems/64f47d41-c852-534b-921e-0532cd0a3bcb
-- title:
--   Forks of unoccupied leaves are dominated adversary moves (width doubling)
-- statement:
--   Let $w\ge 1$, $C\ge 0$, and let $z'(\cdot)$ be a deterministic fractional tree traversal algorithm defined on all well-formed instances of width at most $2w$. Call an instance *lazy for $z'$* if every leaf fork $(\ell_t,c_t)$, $c_t\ge 1$, happens at a leaf on which $z'$ currently puts positive mass, $z'(t-1)_{\ell_t}>0$. Suppose that
--   $$\mathrm{Cost}(z')\le C\,D$$
--   on every well-formed instance of width at most $2w$ and depth $D$ which is lazy for $z'$. Then there exists a fractional algorithm $z(\cdot)$ for width-$w$ instances which is $C$-competitive on all well-formed instances of width at most $w$.
--
--   This makes rigorous the observation that an adversary forking a leaf that the algorithm does not occupy plays a dominated move: such forks are postponed (the leaf is frozen) and replayed as soon as $z'$ moves mass onto the frozen leaf; replaying a fork may create children that are already dead, which is why the width doubles.
--
--   **Formalization Note** Laziness is written out explicitly: for every prefix $p\,(\ell,c)$ of the instance with $c\ge 1$, `0 < z' p ℓ`.
-- source:
--   Cosson–Massoulié, 'Asynchronous Collective Tree Exploration: Communication Meets Randomness' (2025), §5.2, proof of Proposition 5.3, the without-loss-of-generality step and footnotes 10–11 (p. 11).

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal

namespace CollectiveTreeExploration.Async.Optimality

open scoped BigOperators
open CollectiveTreeExploration.Async

/-- Dominated adversary moves (CM25 §5.2, footnote 10): if `z'` is a width-`2w` algorithm that is
`C`-competitive on all instances in which every leaf fork happens at a leaf carrying positive
`z'`-mass, then some width-`w` algorithm is `C`-competitive on all instances. -/
theorem lazy_reduction (w : ℕ) (hw : 1 ≤ w) (C : ℝ) (hC : 0 ≤ C) (z' : LB.FracAlg)
    (hz' : LB.FeasibleW (2 * w) z')
    (hlazy : ∀ h : List LB.Update, LB.WellFormed h → LB.HasWidth (2 * w) h →
      (∀ (p : List LB.Update) (u : LB.Update), p ++ [u] <+: h → 1 ≤ u.2 → 0 < z' p u.1) →
      LB.cost z' h ≤ C * (LB.depth h : ℝ)) :
    ∃ z : LB.FracAlg, LB.FeasibleW w z ∧ LB.Competitive w C z := by sorry

end CollectiveTreeExploration.Async.Optimality
