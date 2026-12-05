-- Prove2me | Theorems.hex_96.hex_b2.Thm_PrimeSpectrum_exists_range_comap_eq_compl_of_isConstructible
-- name    : PrimeSpectrum.exists_range_comap_eq_compl_of_isConstructible
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:30.081558+00:00
-- url     : https://prove2.me/theorems/96b298fd-36b6-5c33-bc30-84ce2c83402a
-- title:
--   The complement of a constructible subset of Spec A is the image of an affine scheme
-- statement:
--   Let $R$ be a commutative ring and $s\subseteq\operatorname{Spec}R$ constructible. There is a ring map $R\to S$ such that the image of $\operatorname{Spec}S\to\operatorname{Spec}R$ is the complement of $s$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 29.4 (tag 00F8), p. 58. Stacks Project, chapter Topology (chapter PDF compiled 2026-07-14), Section 15 (Constructible sets), p. 27–30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u

theorem PrimeSpectrum.exists_range_comap_eq_compl_of_isConstructible
    {R : Type u} [CommRing R] {s : Set (PrimeSpectrum R)}
    (hs : Topology.IsConstructible s) :
    ∃ (S : Type u) (_ : CommRing S) (f : R →+* S),
      Set.range (PrimeSpectrum.comap f) = sᶜ := by sorry
