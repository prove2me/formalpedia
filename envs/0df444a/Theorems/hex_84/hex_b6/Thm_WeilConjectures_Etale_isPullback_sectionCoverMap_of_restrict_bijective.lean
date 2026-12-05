-- Prove2me | Theorems.hex_84.hex_b6.Thm_WeilConjectures_Etale_isPullback_sectionCoverMap_of_restrict_bijective
-- name    : WeilConjectures.Etale.isPullback_sectionCoverMap_of_restrict_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:55.068232+00:00
-- url     : https://prove2.me/theorems/84b6c17b-c6f6-5181-95f2-564b370b4ef2
-- title:
--   An affine morphism over a Hartogs open is a base change of its section scheme
-- statement:
--   `sectionRingMap f` is the ring map $R\to\Gamma(V,\mathcal O)$ of $f:V\to\operatorname{Spec}R$, and `sectionCoverMap f` the morphism $\operatorname{Spec}\Gamma(V,\mathcal O)\to\operatorname{Spec}R$. Let $U\subseteq\operatorname{Spec}R$ be a quasi-compact open with $R\to\Gamma(U,\mathcal O)$ bijective, and $\pi:W\to U$ affine. Then $W\cong\operatorname{Spec}\Gamma(W,\mathcal O)\times_{\operatorname{Spec}R}U$ (cartesian square).
-- source:
--   Stacks Project, chapter Properties of Schemes (chapter PDF compiled 2026-07-14), Lemma 28.2 (tag 0BCK), p. 47. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra

theorem WeilConjectures.Etale.isPullback_sectionCoverMap_of_restrict_bijective {R : Type} [CommRing R]
    (U : (Spec (.of R)).Opens) (hUc : IsCompact (U : Set (Spec (.of R))))
    (hU : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (Spec (.of R)).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op))
    {V' : Scheme.{0}} (π : V' ⟶ U.toScheme) [IsAffineHom π] :
    IsPullback V'.toSpecΓ π (sectionCoverMap (π ≫ U.ι)) U.ι := by sorry
