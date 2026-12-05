-- Prove2me | Theorems.hex_52.hex_17.Thm_Algebra_etale_of_isRegularLocalRing_of_ringKrullDim_eq_two
-- name    : Algebra.etale_of_isRegularLocalRing_of_ringKrullDim_eq_two
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:02:57.958563+00:00
-- url     : https://prove2.me/theorems/52173207-aaf7-55cb-89a4-6417a2803354
-- title:
--   Purity of the branch locus over a regular local ring of dimension two
-- statement:
--   Let $R$ be a regular local ring of dimension $2$ and $B$ a finite torsion-free $R$-algebra whose localizations at maximal ideals are integrally closed domains. If $B$ is unramified over $R$ at every prime not lying over the maximal ideal of $R$, then $B$ is étale over $R$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.1 (Zariski–Nagata purity) and Lemma 2.3.2, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 21.3 (tag 0BMA), case $d=2$, and Lemma 21.2 (tag 0BJH), p. 53. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u

theorem Algebra.etale_of_isRegularLocalRing_of_ringKrullDim_eq_two
    (R : Type u) [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)
    (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B] [Module.IsTorsionFree R B]
    (hB : ∀ (Q : Ideal B) [Q.IsMaximal],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (hunr : ∀ (Q : Ideal B) [Q.IsPrime],
      Q.comap (algebraMap R B) ≠ IsLocalRing.maximalIdeal R → Algebra.IsUnramifiedAt R Q) :
    Algebra.Etale R B := by sorry
