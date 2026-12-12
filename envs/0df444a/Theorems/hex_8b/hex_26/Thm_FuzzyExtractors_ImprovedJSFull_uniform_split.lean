-- Prove2me | Theorems.hex_8b.hex_26.Thm_FuzzyExtractors_ImprovedJSFull_uniform_split
-- name    : FuzzyExtractors.ImprovedJSFull.uniform_split
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T04:54:14.422198+00:00
-- url     : https://prove2.me/theorems/8b26c279-c5a2-5f32-8a2f-169159d99ed4
-- title:
--   Polynomial-time root extraction from separating polynomial tests over a finite field
-- statement:
--   There is a uniform deterministic polynomial-time algorithm which takes a polynomial $P$ over a presented finite field and a list of test polynomials. It returns a success bit and a list of field elements.
--
--   * Success certifies that the list contains exactly the distinct field roots of $P$, with no repetitions.
--   * Failure implies that some two distinct roots $x,y$ have the same zero-test outcome on every test polynomial $T$, that is, $T(x)=0$ if and only if $T(y)=0$.
--
--   The algorithm works over arbitrary polynomial-basis presentations, without enumerating the field. The zero polynomial follows the empty-root-list convention of Polynomial.roots. The Eff predicate uses dense coefficient lists and a single polynomial-time multitape machine.
-- source:
--   Auxiliary deterministic part of Step 4 of Construction 5, Theorem 6.1, Dodis et al., https://arxiv.org/pdf/cs/0602007, pp. 21–22. It refines https://prove2.me/theorems/45431025-06c5-55a0-9abb-238b6ee44f62 with a conditional splitting criterion using arbitrary polynomial tests.

import Mathlib
import Definitions.hex_04.hex_1b.Def_FuzzyExtractors_ImprovedJSFull_Uniform
open FuzzyExtractors.ImprovedJSFull.Uniform Polynomial

theorem FuzzyExtractors.ImprovedJSFull.uniform_split :
    ∃ f : ∀ w : W, Polynomial w.F × List (Polynomial w.F) → Bool × List w.F,
      Eff (poly ⊗ₑ lst poly) (bit ⊗ₑ lst elt) f ∧
      ∀ (w : W) (p : Polynomial w.F) (ts : List (Polynomial w.F)),
      let z := f w (p,ts)
      (z.1 = true → z.2.Nodup ∧ z.2.toFinset = p.roots.toFinset) ∧
      (z.1 = false → ∃ x ∈ p.roots, ∃ y ∈ p.roots, x ≠ y ∧
        ∀ t ∈ ts, t.eval x = 0 ↔ t.eval y = 0) := by sorry
