-- Prove2me | Theorems.hex_b3.hex_5f.Thm_WeilConjectures_Etale_nonempty_algEquiv_pi_of_isIso_sigmaDesc
-- name    : WeilConjectures.Etale.nonempty_algEquiv_pi_of_isIso_sigmaDesc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:13.496802+00:00
-- url     : https://prove2.me/theorems/b35f19d8-b736-5f6a-958a-9ebf7d17c2aa
-- title:
--   Sections giving $\coprod^rU\cong W$ give $\Gamma(W)\cong S^r$
-- statement:
--   Let $U\subseteq\operatorname{Spec}S$ be open with $S\to\Gamma(U,\mathcal O)$ bijective, $\pi:W\to U$ and sections $\sigma_1,\dots,\sigma_r$ of $\pi$ such that $\coprod^rU\to W$ is an isomorphism. Then $\Gamma(W,\mathcal O)\cong S^r$ as $S$-algebras.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_8d.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_PuncturedFiniteEtaleSectionAlgebra

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra

theorem WeilConjectures.Etale.nonempty_algEquiv_pi_of_isIso_sigmaDesc {S : Type} [CommRing S]
    (U : (Spec (.of S)).Opens) (hU : Function.Bijective U.ι.appTop)
    {Vh : Scheme.{0}} (π : Vh ⟶ U.toScheme) (r : ℕ) (σ : Fin r → (U.toScheme ⟶ Vh))
    (hσ : ∀ i, σ i ≫ π = 𝟙 _) (hiso : IsIso (Sigma.desc σ)) :
    letI : Algebra S Γ(Vh, ⊤) := (sectionRingMap (π ≫ U.ι)).toAlgebra
    Nonempty (Γ(Vh, ⊤) ≃ₐ[S] (Fin r → S)) := by sorry
