-- Prove2me | Theorems.hex_b9.hex_df.Thm_WeilConjectures_Etale_exists_etale_lift_OSh
-- name    : WeilConjectures.Etale.exists_etale_lift_OSh
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:10.741163+00:00
-- url     : https://prove2.me/theorems/b9dfadfe-df50-513b-8555-6dbd5325ba33
-- title:
--   Lifting points of an étale algebra to the strict henselization
-- statement:
--   Let $s:\operatorname{Spec}\Omega\to S$ be a geometric point ($\Omega$ separably closed), $\mathcal O^{sh}$ the strict henselization of $S$ at $s$ with its map $\mathcal O^{sh}\to\Omega$, and $A$ an étale $R$-algebra where $\mathcal O^{sh}$ is an $R$-algebra. Every ring map $\beta:A\to\Omega$ compatible on $R$ with $R\to\mathcal O^{sh}\to\Omega$ lifts to an $R$-algebra map $\chi:A\to\mathcal O^{sh}$ with $\chi$ followed by $\mathcal O^{sh}\to\Omega$ equal to $\beta$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 153.11 (tag 08HQ), p. 416. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS), the strict henselization as a colimit over étale neighbourhoods, p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization

set_option autoImplicit false
open WeilConjectures
open CategoryTheory AlgebraicGeometry Polynomial
open WeilConjectures.Etale
universe u

theorem WeilConjectures.Etale.exists_etale_lift_OSh
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A]
    [Algebra R (OSh s)] (β : A →+* Ω)
    (hβ : β.comp (algebraMap R A) = (shToΩ s).hom.comp (algebraMap R (OSh s))) :
    ∃ χ : A →ₐ[R] OSh s, ∀ a, shToΩ s (χ a) = β a := by sorry
