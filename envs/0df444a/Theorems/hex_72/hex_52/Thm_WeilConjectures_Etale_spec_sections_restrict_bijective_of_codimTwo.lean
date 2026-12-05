-- Prove2me | Theorems.hex_72.hex_52.Thm_WeilConjectures_Etale_spec_sections_restrict_bijective_of_codimTwo
-- name    : WeilConjectures.Etale.spec_sections_restrict_bijective_of_codimTwo
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:56.074327+00:00
-- url     : https://prove2.me/theorems/72525ed6-f7aa-5dff-90e5-884ef0060495
-- title:
--   Hartogs for a noetherian normal domain
-- statement:
--   Let $A$ be a noetherian integrally closed domain and $V\subseteq\operatorname{Spec}A$ open with complement of codimension $\ge2$. Then $\Gamma(\operatorname{Spec}A,\mathcal O)\to\Gamma(V,\mathcal O)$ and $A\to\Gamma(V,\mathcal O)$ are bijective.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 b) ($H^0(U,\mathcal O)=A\{t\}$, $H^0(V,\mathcal O)=A$, $H^0(U_\nu,\mathcal O)=A\{t\}/t^{\nu+1}A\{t\}$, a free $A$-module), p. 79 (PDF p. 95). Stacks Project, chapter Properties of Schemes (chapter PDF compiled 2026-07-14), Lemma 12.5 (tag 0345), p. 16. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 157.4 (tag 031S), Serre's criterion, p. 429. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
universe u

theorem WeilConjectures.Etale.spec_sections_restrict_bijective_of_codimTwo
    (A : Type u) [ringA : CommRing A] [noetherianA : IsNoetherianRing A]
    [domainA : IsDomain A] [normalA : IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    Function.Bijective ((Spec (.of A)).presheaf.map
        (homOfLE (show (V : (Spec (.of A)).Opens) ≤ ⊤ from le_top)).op) ∧
      Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (.of A)).presheaf.map
          (homOfLE (show (V : (Spec (.of A)).Opens) ≤ ⊤ from le_top)).op) := by sorry
