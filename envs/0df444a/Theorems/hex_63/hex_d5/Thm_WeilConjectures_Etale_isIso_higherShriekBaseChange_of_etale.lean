-- Prove2me | Theorems.hex_63.hex_d5.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_of_etale
-- name    : WeilConjectures.Etale.isIso_higherShriekBaseChange_of_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:19.021815+00:00
-- url     : https://prove2.me/theorems/63d570e4-0f18-5b8d-8e18-9e140800befa
-- title:
--   Étale base change for compactly supported direct images
-- statement:
--   For open immersions $j:U\to P$, $j':U'\to P'$, morphisms $p:P\to Y$, $p':P'\to Y'$ and cartesian squares $U'=U\times_PP'$, $P'=P\times_YY'$ (along $v:Y'\to Y$), the base change map $v^*R^qp_*j_!\to R^qp'_*j'_!(\cdot)|_{U'}$ is `higherShriekBaseChange`. If $v$ is étale and $p$, $p'$ are quasi-compact and quasi-separated, the base change map is an isomorphism in every degree $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8): $R^pf_*F$ is the sheaf associated to $V\mapsto H^p(X\times_YV,F)$, p. 76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

theorem WeilConjectures.Etale.isIso_higherShriekBaseChange_of_etale {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P)
    (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j] [IsOpenImmersion j']
    [QuasiCompact p] [QuasiSeparated p] [QuasiCompact p'] [QuasiSeparated p']
    {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y} [Etale v]
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (q : ℕ) :
    IsIso (higherShriekBaseChange j p j' p' hJ hP q) := by sorry
