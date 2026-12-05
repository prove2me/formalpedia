-- Prove2me | Theorems.hex_4c.hex_30.Thm_WeilConjectures_Etale_torsor_ring_simplyTransitive
-- name    : WeilConjectures.Etale.torsor_ring_simplyTransitive
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:57.524769+00:00
-- url     : https://prove2.me/theorems/4c30f095-ec6f-52ee-8468-5de33b12de5c
-- title:
--   The torsor group acts simply transitively on geometric points
-- statement:
--   Let $P$ be a finite étale $M$-torsor over $\operatorname{Spec}S$, $D=\Gamma(P,\mathcal O)$, and $\iota:S\to\Omega$ a map to a field. Then $D$ is finite étale over $S$, and for all $S$-algebra maps $\varphi,\psi:D\to\Omega$ there is a unique $m\in M$ with $\psi=\varphi\circ$`torsorRingAut P m`.
--
--   **Formalization Note.** A finite étale $M$-torsor is a `FEtTorsor`: a finite étale morphism $p:P\to X$ with a surjective underlying map and an action $m\mapsto P.\mathrm{act}\,m$ of $M$ by automorphisms over $X$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ), p. 4. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Section 7, discussion of Galois covers (tag 03SF), p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_85.Def_WeilConjectures_Etale_TorsorRingSimplyTransitiveDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.PuncturedSectionAlgebra
variable {S : Type} [CommRing S] {M : Type*} [AddCommGroup M]

theorem WeilConjectures.Etale.torsor_ring_simplyTransitive (P : FEtTorsor (Spec (.of S)) M) (Ω : Type) [Field Ω]
    (ι : S →+* Ω) :
    letI : Algebra S Γ(P.E, ⊤) := (sectionRingMap P.p).toAlgebra
    letI : Algebra S Ω := ι.toAlgebra
    Module.Finite S Γ(P.E, ⊤) ∧ Algebra.Etale S Γ(P.E, ⊤) ∧
      ∀ φ ψ : Γ(P.E, ⊤) →ₐ[S] Ω, ∃! m : M, ψ = φ.comp (torsorRingAut P m).toAlgHom := by sorry
