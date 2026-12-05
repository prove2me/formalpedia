-- Prove2me | Theorems.hex_bc.hex_0a.Thm_WeilConjectures_Etale_sections_pushout_of_top_comparison
-- name    : WeilConjectures.Etale.sections_pushout_of_top_comparison
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:29.599426+00:00
-- url     : https://prove2.me/theorems/bc0a23a1-6c2b-5030-9226-9ffd93bbc019
-- title:
--   Section rings form a pushout when the comparison map is an isomorphism
-- statement:
--   `sectionRingMap f` is the ring map $R\to\Gamma(V,\mathcal O)$ of $f:V\to\operatorname{Spec}R$, and `sectionCoverMap f` the morphism $\operatorname{Spec}\Gamma(V,\mathcal O)\to\operatorname{Spec}R$. For $f:X\to\operatorname{Spec}R$ and $g:\operatorname{Spec}S\to\operatorname{Spec}R$, if the comparison map from the pushout of section rings to $\Gamma(X\times_R\operatorname{Spec}S,\mathcal O)$ is an isomorphism, then the square of section rings is a pushout.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra
open scoped TensorProduct

theorem WeilConjectures.Etale.sections_pushout_of_top_comparison
    {R S : Type u} [ringR : CommRing R] [ringS : CommRing S]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (g : Spec (.of S) ⟶ Spec (.of R))
    [comparisonIso : IsIso (sectionBaseChange f ((Spec (.of S)).topIso.hom ≫ g))] :
    IsPushout (CommRingCat.ofHom (sectionRingMap f))
      (CommRingCat.ofHom (sectionRingMap g))
      (pullback.fst f g).appTop (pullback.snd f g).appTop := by sorry
