-- Prove2me | Theorems.hex_72.hex_20.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_of_X_adic
-- name    : WeilConjectures.PoincareDuality.AcycLocal.isDomain_of_X_adic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:45.849169+00:00
-- url     : https://prove2.me/theorems/72201226-5b46-5da7-b0e0-dc24da1ed4e7
-- title:
--   A domain criterion by X-adic approximation
-- statement:
--   Let $\iota:B[X]\to T$ with $B$ a domain, such that $T$ is $X$-adically separated and every element of $T$ is approximated modulo every power of $X$ by elements of $B[X]$ (with compatible orders). Then $T$ is a domain.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
variable (A : Type) [CommRing A] (I : Ideal A)

theorem WeilConjectures.PoincareDuality.AcycLocal.isDomain_of_X_adic {B T : Type} [CommRing B] [IsDomain B] [CommRing T] [Nontrivial T]
    (ι : B[X] →+* T)
    (hK : ∀ y : T, (∀ n : ℕ, y ∈ Ideal.span {ι X} ^ n) → y = 0)
    (h1 : ∀ (n : ℕ) (y : T), ∃ p : B[X], y - ι p ∈ Ideal.span {ι X} ^ n)
    (h2 : ∀ (n : ℕ) (p : B[X]), ι p ∈ Ideal.span {ι X} ^ n → X ^ n ∣ p) : IsDomain T := by sorry
