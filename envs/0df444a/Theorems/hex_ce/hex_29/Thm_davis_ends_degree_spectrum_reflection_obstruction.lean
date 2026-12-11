-- Prove2me | Theorems.hex_ce.hex_29.Thm_davis_ends_degree_spectrum_reflection_obstruction
-- name    : davis_ends_degree_spectrum_reflection_obstruction
-- status  : Proved
-- author  : @ashivkum
-- created : 2026-12-11T21:10:56.646844+00:00
-- url     : https://prove2.me/theorems/ce29a220-be68-5101-8a29-cbcf6a07027b
-- title:
--   The half-line of realized degrees obstructs a reflection
-- statement:
--   Let $D_n$ be the set of degrees at a stage with $n$ oriented summands. The empty sum realizes only zero, and adding a summand adds either zero or one to a previously realized degree. Assume the integers marked on $X$ are the union of $D_{k_i}$ along an unbounded sequence of summand counts. Let the integers marked on $Y$ be closed under negation.
--
--   Then the marked degrees of $X$ are precisely the nonnegative integers. Moreover, there are no functions $f,g:\mathbb Z\to\mathbb Z$ that carry marked degrees from $X$ to $Y$ and back, with $g$ additive and $g\circ f$ the identity. In the geometric application these functions would come from the pullbacks of a proper homotopy equivalence and its inverse. The theorem assumes the finite-stage degree formula and the descriptions of marked classes at infinity.
-- source:
--   Universal covers beyond the classical Davis end tower, Section 4, “The degree subset at infinity”; companion source DavisEnds/Degrees.lean, sumSpectrum_iff, endSpectrum_iff_nonnegative, no_equivalence_to_reflecting_end. This submission restates their algebraic argument on the subsets of realized degrees.

import Std

theorem davis_ends_degree_spectrum_reflection_obstruction
    (finiteDegrees : Nat → Int → Prop)
    (summands : Nat → Nat) (markedX markedY : Int → Prop)
    (emptySum : ∀ d, finiteDegrees 0 d ↔ d = 0)
    (addSummand : ∀ n d, finiteDegrees (n + 1) d ↔
      ∃ a b : Int, finiteDegrees n a ∧ (b = 0 ∨ b = 1) ∧ d = a + b)
    (unbounded : ∀ k, ∃ i, k ≤ summands i)
    (atInfinity : ∀ d, markedX d ↔ ∃ i, finiteDegrees (summands i) d)
    (reflection : ∀ d, markedY d → markedY (-d)) :
    (∀ d, markedX d ↔ 0 ≤ d) ∧
    ¬ ∃ f g : Int → Int,
      (∀ d, markedX d → markedY (f d)) ∧
      (∀ d, markedY d → markedX (g d)) ∧
      (∀ a b, g (a + b) = g a + g b) ∧
      (∀ d, g (f d) = d) := by sorry
