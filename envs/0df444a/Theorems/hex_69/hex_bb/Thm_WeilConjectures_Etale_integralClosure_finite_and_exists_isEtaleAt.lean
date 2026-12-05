-- Prove2me | Theorems.hex_69.hex_bb.Thm_WeilConjectures_Etale_integralClosure_finite_and_exists_isEtaleAt
-- name    : WeilConjectures.Etale.integralClosure_finite_and_exists_isEtaleAt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:15.709385+00:00
-- url     : https://prove2.me/theorems/69bbcab5-893a-5ed8-b2f6-e877d50ede57
-- title:
--   The integral closure in a finite étale generic algebra is finite and generically étale
-- statement:
--   Let $A\subseteq B$ be domains with $B$ noetherian and integrally closed, $B_F$ the localization of $B$ at the nonzero elements of $A$ (a domain), and $E$ a domain finite étale over $B_F$. Then the integral closure $C$ of $B$ in $E$ is finite over $B$, and there is $f\neq0$ in $A$ such that $C$ is étale over $B$ at every prime not containing $f$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, 2.3.3, reductions a)–e) in the proof of Proposition 2.3, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 161.8 (tag 032L), p. 442. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped nonZeroDivisors

theorem WeilConjectures.Etale.integralClosure_finite_and_exists_isEtaleAt (A B BF E : Type) [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Algebra A B]
    [FaithfulSMul A B] [CommRing BF] [IsDomain BF] [Algebra B BF]
    [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) BF]
    [CommRing E] [IsDomain E] [Algebra B E] [Algebra BF E] [IsScalarTower B BF E]
    [Module.Finite BF E] [Algebra.Etale BF E] :
    Module.Finite B (integralClosure B E) ∧ ∃ f : A, f ≠ 0 ∧
      ∀ (Q : Ideal (integralClosure B E)) [Q.IsPrime],
        algebraMap B (integralClosure B E) (algebraMap A B f) ∉ Q → Algebra.IsEtaleAt B Q := by sorry
