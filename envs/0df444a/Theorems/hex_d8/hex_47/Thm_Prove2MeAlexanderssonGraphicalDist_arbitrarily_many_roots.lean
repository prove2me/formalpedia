-- Prove2me | Theorems.hex_d8.hex_47.Thm_Prove2MeAlexanderssonGraphicalDist_arbitrarily_many_roots
-- name    : Prove2MeAlexanderssonGraphicalDist.arbitrarily_many_roots
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:25:35.131096+00:00
-- url     : https://prove2.me/theorems/d847266d-df28-5eb7-84dd-b9e153a5fdef
-- title:
--   Connected width-two chordal graphs with arbitrarily many distinct nonreal zeros
-- statement:
--   For each even r≥2 there is an ordered connected simple graph with a width-two perfect elimination ordering and a triangle, hence chordal of treewidth two, whose graphical dist polynomial has r distinct nonreal roots. [Original source](https://github.com/PerAlexandersson/RealRooted/issues/2641) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-graphical-dist/proof.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-graphical-dist/review.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-graphical-dist/FORMALIZATION.md)
-- source:
--   Per Alexandersson, graphical dist conjecture for acyclic orientations, https://github.com/PerAlexandersson/RealRooted/issues/2641

import Definitions.hex_1b.hex_5c.Def_Prove2MeAlexanderssonGraphicalDist

open Prove2MeAlexanderssonGraphicalDist

open scoped BigOperators

theorem Prove2MeAlexanderssonGraphicalDist.arbitrarily_many_roots (r : ℕ) (hr : 2 ≤ r) (he : Even r) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.Connected ∧ ChordalWidthTwo G ∧
      ∃ z : Fin r → ℂ, Function.Injective z ∧
        ∀ i, (distPolynomial G).eval (z i)=0 ∧ (z i).im ≠ 0 := by sorry
