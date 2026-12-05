-- Prove2me | Theorems.hex_7e.hex_f2.Thm_Algebra_etale_of_isRegularLocalRing_of_ringKrullDim_eq_two_of_isDomain
-- name    : Algebra.etale_of_isRegularLocalRing_of_ringKrullDim_eq_two_of_isDomain
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:02:58.857644+00:00
-- url     : https://prove2.me/theorems/7ef2c822-018e-51a7-85c6-4d5a253cbb2a
-- title:
--   Purity of the branch locus in dimension two, integral case
-- statement:
--   Let $R$ be a regular local ring of dimension $2$ and $C$ a finite $R$-algebra which is an integrally closed domain with $R\to C$ injective. If $C$ is unramified over $R$ at every prime not lying over the maximal ideal of $R$, then $C$ is étale over $R$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.1 (Zariski–Nagata purity) and Lemma 2.3.2, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 21.3 (tag 0BMA), case $d=2$, and Lemma 21.2 (tag 0BJH), p. 53. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u

theorem Algebra.etale_of_isRegularLocalRing_of_ringKrullDim_eq_two_of_isDomain
    (R : Type u) [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)
    (C : Type u) [CommRing C] [IsDomain C] [IsIntegrallyClosed C] [Algebra R C] [Module.Finite R C]
    [FaithfulSMul R C]
    (hC : ∀ (Q : Ideal C) [Q.IsPrime],
      Q.comap (algebraMap R C) ≠ IsLocalRing.maximalIdeal R → Algebra.IsUnramifiedAt R Q) :
    Algebra.Etale R C := by sorry
