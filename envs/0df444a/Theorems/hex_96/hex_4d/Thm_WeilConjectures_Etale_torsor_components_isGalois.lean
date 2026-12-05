-- Prove2me | Theorems.hex_96.hex_4d.Thm_WeilConjectures_Etale_torsor_components_isGalois
-- name    : WeilConjectures.Etale.torsor_components_isGalois
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:36.017701+00:00
-- url     : https://prove2.me/theorems/964d05fb-284a-5447-a58b-682964c237e6
-- title:
--   Components of a finite étale torsor over a normal domain are Galois
-- statement:
--   Let $S$ be a noetherian integrally closed domain, $M$ a finite abelian group, $P$ a finite étale $M$-torsor over $\operatorname{Spec}S$ and $D=\Gamma(P,\mathcal O)$. Then $D$ is finite étale over $S$, reduced, with finitely many minimal primes, pairwise comaximal; for each minimal prime $\mathfrak q$, $D/\mathfrak q$ is finite étale over $S$ and $\operatorname{Frac}(D/\mathfrak q)$ is a finite Galois extension of $\operatorname{Frac}S$ of degree dividing $|M|$.
--
--   **Formalization Note.** A finite étale $M$-torsor is a `FEtTorsor`: a finite étale morphism $p:P\to X$ with a surjective underlying map and an action $m\mapsto P.\mathrm{act}\,m$ of $M$ by automorphisms over $X$.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Section 7, discussion of Galois covers (tag 03SF), p. 16. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 163.9 (tag 033C), p. 454. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.16 (tag 030C), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra
import Definitions.hex_40.hex_42.Def_WeilConjectures_P1Proper_Torsor0A5GBasic

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.PuncturedSectionAlgebra
open scoped nonZeroDivisors

theorem WeilConjectures.Etale.torsor_components_isGalois (S : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [IsNoetherianRing S] {M : Type*} [AddCommGroup M] [Finite M]
    (P : FEtTorsor (Spec (.of S)) M) :
    letI : Algebra S Γ(P.E, ⊤) := (sectionRingMap P.p).toAlgebra
    Module.Finite S Γ(P.E, ⊤) ∧ Algebra.Etale S Γ(P.E, ⊤) ∧
      (minimalPrimes Γ(P.E, ⊤)).Finite ∧ IsReduced Γ(P.E, ⊤) ∧
      (∀ q ∈ minimalPrimes Γ(P.E, ⊤), ∀ q' ∈ minimalPrimes Γ(P.E, ⊤), q ≠ q' → q ⊔ q' = ⊤) ∧
      ∀ q ∈ minimalPrimes Γ(P.E, ⊤),
        Algebra.Etale S (Γ(P.E, ⊤) ⧸ q) ∧ Module.Finite S (Γ(P.E, ⊤) ⧸ q) ∧
        ∀ (K L : Type) [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
          [Algebra (Γ(P.E, ⊤) ⧸ q) L] [IsFractionRing (Γ(P.E, ⊤) ⧸ q) L] [Algebra S L]
          [IsScalarTower S (Γ(P.E, ⊤) ⧸ q) L] [Algebra K L] [IsScalarTower S K L],
          IsGalois K L ∧ FiniteDimensional K L ∧ Module.finrank K L ∣ Nat.card M := by sorry
