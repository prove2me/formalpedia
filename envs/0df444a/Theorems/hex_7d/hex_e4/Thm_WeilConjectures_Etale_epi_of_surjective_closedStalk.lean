-- Prove2me | Theorems.hex_7d.hex_e4.Thm_WeilConjectures_Etale_epi_of_surjective_closedStalk
-- name    : WeilConjectures.Etale.epi_of_surjective_closedStalk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:43.289806+00:00
-- url     : https://prove2.me/theorems/7de448bb-d832-5257-af6e-2010aa999201
-- title:
--   A map to a constant sheaf on a strictly henselian base, surjective at the closed point, is an epimorphism
-- statement:
--   Let $R$ be a strictly henselian local ring and $c:R\to\Omega$ a ring map to a separably closed field whose kernel is the maximal ideal (a geometric point over the closed point). Let $M$ be an abelian group and $\gamma:F\to M$ a morphism to the constant sheaf on $\operatorname{Spec}(R)_{\mathrm{et}}$. If $\gamma$ is surjective on stalks at $\operatorname{Spec}\Omega\to\operatorname{Spec}R$, then $\gamma$ is an epimorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.1 (tag 03QO): over a strictly henselian local ring $\Gamma(S,F)=F_{\bar s}$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing Opposite FiniteFields.Etale WeilConjectures.Etale

theorem WeilConjectures.Etale.epi_of_surjective_closedStalk {R : Type} [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (ResidueField R)] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (c : R →+* Ω) (hc : ∀ r : R, c r = 0 ↔ r ∈ maximalIdeal R)
    {F : SmallEtaleAbelianSheaf (Spec (.of R))} (M : Ab.{1})
    (γ : F ⟶ (constantSheaf (smallEtaleSiteTopology (Spec (.of R))) Ab.{1}).obj M)
    (hγ : Function.Surjective
      ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))).sheafFiber.map γ)) :
    Epi γ := by sorry
