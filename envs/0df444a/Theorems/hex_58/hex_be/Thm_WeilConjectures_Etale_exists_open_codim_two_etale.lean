-- Prove2me | Theorems.hex_58.hex_be.Thm_WeilConjectures_Etale_exists_open_codim_two_etale
-- name    : WeilConjectures.Etale.exists_open_codim_two_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:28.584552+00:00
-- url     : https://prove2.me/theorems/58be3db9-e1e2-5985-920e-121574b6e6a5
-- title:
--   Étaleness off codimension two from height one primes
-- statement:
--   Let $A\subseteq A_2$ be domains with $A_2$ finite over $A$ and $A$ integrally closed, $A_2\to B_2\to C$ with $C$ finitely presented over $B_2$, and $f\neq0$ in $A$. Assume $C$ is étale over $B_2$ at primes not containing $f$, and, for every height one prime $\mathfrak p\ni f$, at every prime disjoint from the image of $A\setminus\mathfrak p$. Then there is an open $V\subseteq\operatorname{Spec}A_2$ with complement of codimension $\ge2$ such that $C$ is étale over $B_2$ at every prime whose contraction to $A_2$ lies in $V$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, 2.3.3, reductions a)–e) in the proof of Proposition 2.3, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Proposition 38.7 (tag 00H8), going down, p. 86. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 112.7 (tag 00ON), p. 269. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement

set_option autoImplicit false
set_option linter.style.haveILetI false

theorem WeilConjectures.Etale.exists_open_codim_two_etale (A A₂ B₂ C : Type) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing A₂] [IsDomain A₂] [Algebra A A₂] [FaithfulSMul A A₂]
    [Module.Finite A A₂] [CommRing B₂] [CommRing C] [Algebra A₂ B₂] [Algebra B₂ C]
    [Algebra A₂ C] [IsScalarTower A₂ B₂ C] [Algebra A C] [IsScalarTower A A₂ C]
    [Algebra.FinitePresentation B₂ C] (f : A) (hf0 : f ≠ 0)
    (hf : ∀ (Q : Ideal C) [Q.IsPrime], algebraMap A C f ∉ Q → Algebra.IsEtaleAt B₂ Q)
    (hp : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 → f ∈ p →
      ∀ (Q : Ideal C) [Q.IsPrime], Disjoint (Q : Set C) (p.primeCompl.map (algebraMap A C)) →
        Algebra.IsEtaleAt B₂ Q) :
    ∃ V : TopologicalSpace.Opens (PrimeSpectrum A₂), PrimeSpectrum.ComplementCodimAtLeastTwo V ∧
      ∀ (Q : Ideal C) [hQ : Q.IsPrime],
        (⟨Q.comap (algebraMap A₂ C), Ideal.comap_isPrime _ Q⟩ : PrimeSpectrum A₂) ∈ V →
          Algebra.IsEtaleAt B₂ Q := by sorry
