-- Prove2me | Theorems.hex_51.hex_c9.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_strictHenselization
-- name    : WeilConjectures.Etale.isIso_higherShriekBaseChange_strictHenselization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:11.037157+00:00
-- url     : https://prove2.me/theorems/51c97a5d-4245-57d4-9de1-4b3d199cc653
-- title:
--   Base change to the strict henselization for a proper model
-- statement:
--   For open immersions $j:U\to P$, $j':U'\to P'$, morphisms $p:P\to Y$, $p':P'\to Y'$ and cartesian squares $U'=U\times_PP'$, $P'=P\times_YY'$ (along $v:Y'\to Y$), the base change map $v^*R^qp_*j_!\to R^qp'_*j'_!(\cdot)|_{U'}$ is `higherShriekBaseChange`. Let $V$ be affine, $v$ a geometric point of $V$, $p:P\to V$ proper and $(j',p')$ a model over $\operatorname{Spec}\mathcal O^{sh}_{V,v}$ related to $(j,p)$ by cartesian squares along the canonical map $\operatorname{Spec}\mathcal O^{sh}\to V$. Then the base change map is an isomorphism in every degree.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.5 (tag 03Q6), p. 76. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8): $R^pf_*F$ is the sheaf associated to $V\mapsto H^p(X\times_YV,F)$, p. 76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.ShStalk
universe u

theorem WeilConjectures.Etale.isIso_higherShriekBaseChange_strictHenselization {V : Scheme.{u}} [IsAffine V]
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (v : Spec (.of Ω₀) ⟶ V) {U P U' P' : Scheme.{u}}
    (j : U ⟶ P) (p : P ⟶ V) (j' : U' ⟶ P') (p' : P' ⟶ Spec (OSh v)) [IsOpenImmersion j]
    [IsOpenImmersion j'] [IsProper p] {i : P' ⟶ P} {u : U' ⟶ U}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p (tc v)) (q : ℕ) :
    IsIso (higherShriekBaseChange j p j' p' hJ hP q) := by sorry
