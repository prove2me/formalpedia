-- Prove2me | Theorems.hex_da.hex_57.Thm_PrimeSpectrum_height_ge_two_of_finite_integral_preimage
-- name    : PrimeSpectrum.height_ge_two_of_finite_integral_preimage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:30.517793+00:00
-- url     : https://prove2.me/theorems/da5798f4-c10e-5b20-8ae9-e30daa4eb598
-- title:
--   Codimension at least two is preserved by finite extensions of a normal domain
-- statement:
--   Let $A\subseteq B$ be domains with $B$ finite over $A$ and $A$ integrally closed, and $Z\subseteq\operatorname{Spec}A$ a set of primes of height $\ge2$. Every prime of $B$ lying over a point of $Z$ has height $\ge2$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Proposition 38.7 (tag 00H8), going down, p. 86. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 112.7 (tag 00ON), p. 269. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u v

theorem PrimeSpectrum.height_ge_two_of_finite_integral_preimage
    (A : Type u) (B : Type v) [hA : CommRing A] [hB : CommRing B]
    [hDomainA : IsDomain A] [hDomainB : IsDomain B] [hAB : Algebra A B]
    [hInjective : FaithfulSMul A B] [hFinite : Module.Finite A B]
    [hNormal : IsIntegrallyClosed A] (Z : Set (PrimeSpectrum A))
    (hZ : ∀ p ∈ Z, 2 ≤ p.asIdeal.height) :
    ∀ q ∈ (PrimeSpectrum.comap (algebraMap A B)) ⁻¹' Z,
      2 ≤ q.asIdeal.height := by sorry
