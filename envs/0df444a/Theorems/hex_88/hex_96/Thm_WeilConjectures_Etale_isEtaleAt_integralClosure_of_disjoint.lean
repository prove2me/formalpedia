-- Prove2me | Theorems.hex_88.hex_96.Thm_WeilConjectures_Etale_isEtaleAt_integralClosure_of_disjoint
-- name    : WeilConjectures.Etale.isEtaleAt_integralClosure_of_disjoint
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:23.510379+00:00
-- url     : https://prove2.me/theorems/8896c573-5ea4-550e-bf8b-44e5b78a62c1
-- title:
--   The integral closure is étale at primes avoiding the inverted elements
-- statement:
--   Let $A\to B$, $B_F$ the localization of $B$ at the nonzero elements of $A$, and $E$ integral and étale over $B_F$. The integral closure of $B$ in $E$ is étale over $B$ at every prime disjoint from the image of $A\setminus0$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.3 (tag 00U2), p. 382. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped nonZeroDivisors

theorem WeilConjectures.Etale.isEtaleAt_integralClosure_of_disjoint (A B BF E : Type) [CommRing A] [CommRing B]
    [Algebra A B] [CommRing BF] [Algebra B BF]
    [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) BF]
    [CommRing E] [Algebra B E] [Algebra BF E] [IsScalarTower B BF E] [Algebra.IsIntegral BF E]
    [Algebra.Etale BF E] (Q : Ideal (integralClosure B E)) [Q.IsPrime]
    (hQ : Disjoint (Q : Set (integralClosure B E))
      (Algebra.algebraMapSubmonoid (integralClosure B E) (Algebra.algebraMapSubmonoid B A⁰))) :
    Algebra.IsEtaleAt B Q := by sorry
