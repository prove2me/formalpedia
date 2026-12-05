-- Prove2me | Theorems.hex_b3.hex_d5.Thm_WeilConjectures_Etale_henselianOrigin_finiteEtale_sections_extension
-- name    : WeilConjectures.Etale.henselianOrigin_finiteEtale_sections_extension
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:53.440293+00:00
-- url     : https://prove2.me/theorems/b3d55d44-ded2-5f82-add8-292eeb41cfb7
-- title:
--   Finite étale covers of $V'$ are restrictions of $\operatorname{Spec}\Gamma$, compatibly with flat base change
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$; for an open $V\subseteq\operatorname{Spec}R$, $V'$ (Lean `originalOpen R V`) is its preimage in $\operatorname{Spec}R\langle t\rangle$, and the level-zero subscheme of $V'$ (Lean `originalLevel R V 0`) is $V'\cap\{t=0\}$. `sectionRingMap f` is the ring map $R\to\Gamma(V,\mathcal O)$ of $f:V\to\operatorname{Spec}R$, and `sectionCoverMap f` the morphism $\operatorname{Spec}\Gamma(V,\mathcal O)\to\operatorname{Spec}R$. Let $A$ be a noetherian integrally closed local domain and $V$ open with complement of codimension $\ge2$. For every finite étale $\pi:W\to V'$: $W\cong\operatorname{Spec}\Gamma(W,\mathcal O)\times_{\operatorname{Spec}A\langle t\rangle}V'$, and for every flat $g:T\to\operatorname{Spec}A\langle t\rangle$ with $T$ locally noetherian and every affine open $W_0\subseteq T$, the comparison map from the pushout of $\Gamma(W,\mathcal O)$ and $\Gamma(W_0,\mathcal O)$ to $\Gamma(W\times W_0,\mathcal O)$ (Lean `sectionBaseChange`) is an isomorphism.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 21.5 (tag 0EY6), p. 55–56. Stacks Project, chapter Cohomology of Schemes (chapter PDF compiled 2026-07-14), Lemma 5.2 (tag 02KH), flat base change, p. 10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra

theorem WeilConjectures.Etale.henselianOrigin_finiteEtale_sections_extension
    (A : Type) [hA : CommRing A] [hLocal : IsLocalRing A]
    [hNoeth : IsNoetherianRing A] [hDomain : IsDomain A]
    [hNormal : IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    let R := Polynomial.henselianOrigin A
    let q : Spec (.of R) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A R))
    let U := q ⁻¹ᵁ V
    ∀ {Vprime : Scheme.{0}} (π : Vprime ⟶ U.toScheme)
      [hFinite : IsFinite π] [hEtale : Etale π],
      let f := π ≫ U.ι
      IsPullback Vprime.toSpecΓ π (sectionCoverMap f) U.ι ∧
      ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of R)) [hg : Flat g]
        [hT : IsLocallyNoetherian T] (W : T.affineOpens),
        IsIso (sectionBaseChange f (W.1.ι ≫ g)) := by sorry
