-- Prove2me | Theorems.hex_8a.hex_89.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_iso_comp_tc
-- name    : WeilConjectures.Etale.isIso_higherShriekBaseChange_iso_comp_tc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:36:53.591126+00:00
-- url     : https://prove2.me/theorems/8a891698-e6c0-452b-b605-b1fc14f1c8ba
-- title:
--   Base change to a strict henselization through an isomorphism
-- statement:
--   For open immersions $j:U\to P$, $j':U'\to P'$, morphisms $p:P\to Y$, $p':P'\to Y'$ and cartesian squares $U'=U\times_PP'$, $P'=P\times_YY'$ (along $v:Y'\to Y$), the base change map $v^*R^qp_*j_!\to R^qp'_*j'_!(\cdot)|_{U'}$ is `higherShriekBaseChange`. Let $V$ be affine, $v$ a geometric point of $V$, $e:X'\to\operatorname{Spec}\mathcal O^{sh}_{V,v}$ an isomorphism and $Y'=X'$ mapping to $V$ through $e$ and the canonical map $\operatorname{Spec}\mathcal O^{sh}\to V$, with $p$, $p'$ quasi-compact and quasi-separated. Then the base change map is an isomorphism in every degree $q$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.5 (tag 03Q6), p. 76. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8): $R^pf_*F$ is the sheaf associated to $V\mapsto H^p(X\times_YV,F)$, p. 76. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.ShStalk

theorem WeilConjectures.Etale.isIso_higherShriekBaseChange_iso_comp_tc {V : Scheme.{0}} [IsAffine V] {Ω₀ : Type}
    [Field Ω₀] [IsSepClosed Ω₀] (v : Spec (.of Ω₀) ⟶ V) {X' : Scheme.{0}} (e : X' ⟶ Spec (OSh v))
    [IsIso e] {U P U' P' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ V) (j' : U' ⟶ P') (p' : P' ⟶ X')
    [IsOpenImmersion j] [IsOpenImmersion j'] [QuasiCompact p] [QuasiSeparated p]
    [QuasiCompact p'] [QuasiSeparated p'] {i : P' ⟶ P} {u : U' ⟶ U}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p (e ≫ tc v)) (q : ℕ) :
    IsIso (higherShriekBaseChange j p j' p' hJ hP q) := by sorry
