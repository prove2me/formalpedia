-- Prove2me | Theorems.hex_8d.hex_6e.Thm_WeilConjectures_Etale_isEtaleAt_of_isUnramifiedAt_of_isRegularLocalRing
-- name    : WeilConjectures.Etale.isEtaleAt_of_isUnramifiedAt_of_isRegularLocalRing
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:26.559944+00:00
-- url     : https://prove2.me/theorems/8d6e3549-be59-56f5-a24e-71dea5b63844
-- title:
--   Purity: unramified in codimension one over a regular local ring of dimension two gives étale
-- statement:
--   Let $R$ be a domain, $B$ a finite torsion-free $R$-algebra whose localizations at primes are integrally closed domains, and $\mathfrak m$ a maximal ideal of $R$ with $R_{\mathfrak m}$ regular of dimension $2$. If $B$ is unramified over $R$ at every prime whose contraction is strictly contained in $\mathfrak m$, then $B$ is étale over $R$ at every prime over $\mathfrak m$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.1 (Zariski–Nagata purity) and Lemma 2.3.2, pp. 60–61 (PDF pp. 65–66). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u

theorem WeilConjectures.Etale.isEtaleAt_of_isUnramifiedAt_of_isRegularLocalRing
    {R B : Type u} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Module.IsTorsionFree R B]
    (hnorm : ∀ (Q : Ideal B) [Q.IsPrime],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (m : Ideal R) [m.IsMaximal] [IsRegularLocalRing (Localization.AtPrime m)]
    (hdim : ringKrullDim (Localization.AtPrime m) = 2)
    (hunr : ∀ (Q : Ideal B) [Q.IsPrime], Q.comap (algebraMap R B) ≤ m →
      Q.comap (algebraMap R B) ≠ m → Algebra.IsUnramifiedAt R Q)
    (Q : Ideal B) [Q.IsPrime] (hQ : Q.comap (algebraMap R B) = m) : Algebra.IsEtaleAt R Q := by sorry
