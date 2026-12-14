-- Prove2me | Theorems.hex_59.hex_ba.Thm_POLY_Polynomial_exists_sub_mem_and_eval_mem_pow
-- name    : POLY.Polynomial.exists_sub_mem_and_eval_mem_pow
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T21:05:34.097498+00:00
-- url     : https://prove2.me/theorems/59baa197-24c5-5f2f-8755-383edf62a2e3
-- title:
--   Newton lifting modulo powers of an ideal
-- statement:
--   For a commutative ring S, ideal J, polynomial f, and b₀,w with f(b₀) in J and 1−w f'(b₀) in J, for every j there is b≡b₀ mod J with f(b) in J^{j+1}.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/POLY/Irreducibility/HilbertHensel.lean#L51-L85

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Quotient.Operations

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

/-- **Newton's iteration** modulo powers of an ideal: if `f(b₀) ∈ J` and `w f'(b₀) ≡ 1` modulo
`J`, then for every `j` there is `b ≡ b₀ (mod J)` with `f(b) ∈ J^(j+1)`. -/
theorem exists_sub_mem_and_eval_mem_pow {S : Type*} [CommRing S] {J : Ideal S} {f : S[X]}
    {b₀ w : S} (hf : f.eval b₀ ∈ J) (hw : 1 - w * f.derivative.eval b₀ ∈ J) (j : ℕ) :
    ∃ b, b - b₀ ∈ J ∧ f.eval b ∈ J ^ (j + 1) := by sorry













end Polynomial

namespace Matrix



end Matrix

end POLY
