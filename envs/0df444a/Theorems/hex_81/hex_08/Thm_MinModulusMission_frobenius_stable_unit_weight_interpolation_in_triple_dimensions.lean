-- Prove2me | Theorems.hex_81.hex_08.Thm_MinModulusMission_frobenius_stable_unit_weight_interpolation_in_triple_dimensions
-- name    : MinModulusMission.frobenius_stable_unit_weight_interpolation_in_triple_dimensions
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-22T22:09:44.067984+00:00
-- url     : https://prove2.me/theorems/81082105-af59-4731-961c-fce2aaa47692
-- title:
--   Unit-weight Frobenius-stable interpolation on 2^n-2 points for every triple dimension
-- statement:
--   For each positive dimension n divisible by three, there is a set of 2^n-2 distinct normalized points in the n-dimensional torus over GF(4) such that summing evaluations at these points, with every weight equal to one, extracts the coefficient of the product of all n variables from every homogeneous degree-n polynomial. Every coordinate is a cube root of unity, and coordinatewise squaring permutes the point set.
--
--   The Lean statement uses n=m+1, indexes variables by Option (Fin m), and writes the squarefree exponent vector as the constant-one finitely supported function. This gives an unbounded family, including n>=144, showing that nonzero coordinates, unit weights, Frobenius stability and a dimension cutoff do not imply a general 2^n-1 interpolation-rank lower bound.
--
--   This is not a valid cyclic tuple and is not a counterexample to the min-modulus mission. The point count is even and remains at least the weaker mission threshold 2^n-2^floor(log_2 n). No mission leaf or missing signed-loss upper estimate is proved here.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open Finset
open scoped Classical

theorem MinModulusMission.frobenius_stable_unit_weight_interpolation_in_triple_dimensions (m : ℕ) (hdiv : 3 ∣ m+1) :
    ∃ S : Finset (Option (Fin m) → GaloisField 2 2),
      S.card=2^(m+1)-2 ∧
      (∀ p ∈ S, p none=1 ∧ ∀ i, p i ≠ 0 ∧ (p i)^3=1) ∧
      (∀ p ∈ S, (fun i => (p i)^2) ∈ S) ∧
      (∀ f : MvPolynomial (Option (Fin m)) (GaloisField 2 2),
        f.IsHomogeneous (m+1) →
        (∑ p ∈ S, MvPolynomial.eval p f)=
          f.coeff (Finsupp.equivFunOnFinite.symm (fun _ => 1))) := by sorry
