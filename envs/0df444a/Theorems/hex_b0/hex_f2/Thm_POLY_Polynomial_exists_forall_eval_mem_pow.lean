-- Prove2me | Theorems.hex_b0.hex_f2.Thm_POLY_Polynomial_exists_forall_eval_mem_pow
-- name    : POLY.Polynomial.exists_forall_eval_mem_pow
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:20:02.2096+00:00
-- url     : https://prove2.me/theorems/b0f2a91e-4d76-5e1e-8c2c-9a5fc74e379b
-- title:
--   Newton lifting along a polynomial parameter
-- statement:
--   Let O be a commutative ring, P a maximal ideal, G(t,y) a bivariate polynomial and q∈P. Suppose r is a root modulo P of G(t₁,y) and the y derivative at r is not in P. For each natural K there is B∈O[X] such that for all s∈O, B(qs)≡r mod P and G(t₁+qs,B(qs))∈P^K.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertHensel.lean#L146-L193

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Theorems.hex_59.hex_ba.Thm_POLY_Polynomial_exists_sub_mem_and_eval_mem_pow

set_option autoImplicit false

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Hensel lifting along a parameter

Algebraic tools for the `𝔭`-adic proof of Hilbert's irreducibility theorem
(`POLY.Irreducibility.HilbertIntegral`).

Let `O` be a commutative ring, `𝔭` a maximal ideal of `O`, `G(t, y) ∈ O[t][y]`, and `r` a simple
root of `G(t₁, y)` modulo `𝔭`. Newton's iteration in the ring `O[u]` with respect to the ideal
`(𝔭, u)` produces a polynomial `B(u)` with `G(t₁ + u, B(u)) ≡ 0` modulo `(𝔭, u)^K`. For
`q ∈ 𝔭` and `s ∈ O` the root `μ` of `G(t₁ + q s, y)` with `μ ≡ r (mod 𝔭)` is therefore congruent
modulo `𝔭^K` to `B(q s) ≡ ∑_{k < K} b_k q^k s^k`, a polynomial of degree less than `K` in `s`.
A matrix whose last column is congruent modulo an ideal to a combination of the other columns
has its determinant in that ideal.

## Main results

* `POLY.Polynomial.exists_sub_mem_and_eval_mem_pow`: Newton's iteration modulo powers of an
  ideal.
* `POLY.Polynomial.sub_mem_pow_of_eval_mem_pow`: uniqueness of a simple root modulo `𝔭^n`.
* `POLY.Polynomial.exists_forall_eval_mem_pow`: Newton's iteration along a parameter.
* `POLY.Polynomial.exists_forall_sub_sum_mem_pow`: the roots of `G(t₁ + q s, y)` in the residue
  class of a simple root of `G(t₁, y)` modulo `𝔭` are congruent modulo `𝔭^K` to the values of a
  polynomial of degree less than `K` in `s`.
* `POLY.Matrix.det_mem_of_forall_sub_sum_mem`: the determinant criterion.
-/


open Polynomial
open scoped Matrix

namespace POLY

namespace Polynomial











/-- **Newton's iteration along a parameter.** If `r` is a simple root of `G(t₁, y)` modulo a
maximal ideal `𝔭` and `q ∈ 𝔭`, there is a polynomial `B` with `B(q s) ≡ r (mod 𝔭)` and
`G(t₁ + q s, B(q s)) ∈ 𝔭^K` for all `s`. -/
theorem exists_forall_eval_mem_pow {O : Type*} [CommRing O] {P : Ideal O} [P.IsMaximal]
    (G : O[X][X]) {t₁ q r : O} (hq : q ∈ P) (hr : (G.map (evalRingHom t₁)).eval r ∈ P)
    (hr' : (G.derivative.map (evalRingHom t₁)).eval r ∉ P) (K : ℕ) :
    ∃ B : O[X], ∀ s : O, B.eval (q * s) - r ∈ P ∧
      (G.map (evalRingHom (t₁ + q * s))).eval (B.eval (q * s)) ∈ P ^ K := by sorry



end Polynomial

namespace Matrix



end Matrix

end POLY
