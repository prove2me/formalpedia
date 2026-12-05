-- Prove2me | Theorems.hex_ad.hex_9c.Thm_WeilConjectures_Etale_finiteFree_sections_restrict_bijective_of_codimTwo
-- name    : WeilConjectures.Etale.finiteFree_sections_restrict_bijective_of_codimTwo
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:28.383433+00:00
-- url     : https://prove2.me/theorems/ad9c7c1c-7231-5c7f-94fc-8176dd65519d
-- title:
--   Hartogs for a finite free algebra
-- statement:
--   Let $A$ be a noetherian integrally closed domain, $C$ a finite free $A$-algebra and $V\subseteq\operatorname{Spec}A$ open with complement of codimension $\ge2$. Then restriction from $\operatorname{Spec}C$ to the preimage of $V$ is bijective on global sections.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 b) ($H^0(U,\mathcal O)=A\{t\}$, $H^0(V,\mathcal O)=A$, $H^0(U_\nu,\mathcal O)=A\{t\}/t^{\nu+1}A\{t\}$, a free $A$-module), p. 79 (PDF p. 95). Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 11.7 (tag 01SB), p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u

theorem WeilConjectures.Etale.finiteFree_sections_restrict_bijective_of_codimTwo
    (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Module.Free A C] [Module.Finite A C]
    (V : Opens (PrimeSpectrum A)) (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    Function.Bijective ((Spec (.of C)).presheaf.map (homOfLE (show
      (Spec.map (CommRingCat.ofHom (algebraMap A C))) ⁻¹ᵁ (V : (Spec (.of A)).Opens) ≤ ⊤
        from le_top)).op) := by sorry
