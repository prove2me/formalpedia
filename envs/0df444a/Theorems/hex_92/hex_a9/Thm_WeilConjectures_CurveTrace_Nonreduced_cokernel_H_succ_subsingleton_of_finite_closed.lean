-- Prove2me | Theorems.hex_92.hex_a9.Thm_WeilConjectures_CurveTrace_Nonreduced_cokernel_H_succ_subsingleton_of_finite_closed
-- name    : WeilConjectures.CurveTrace.Nonreduced.cokernel_H_succ_subsingleton_of_finite_closed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:40.297023+00:00
-- url     : https://prove2.me/theorems/92a9c60a-bf45-5d44-bafd-613fc074782a
-- title:
--   Cohomology in positive degree of a cokernel supported on a finite closed subset vanishes
-- statement:
--   Let $k$ be separably closed, $b:Y\to\operatorname{Spec}k$, $i:T\to Y$ a closed immersion with $bi$ finite, and $t:F\to G$ a map of abelian étale sheaves on $Y$ whose restriction to the open complement of $T$ is an isomorphism. Then $H^{q+1}(Y,\operatorname{coker}t)=0$ for every $q\in\mathbb N$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.46.4 (tag 04CA), p. 69; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.cokernel_H_succ_subsingleton_of_finite_closed
    {k : Type} [Field k] [IsSepClosed k] {Y T : Scheme.{0}}
    (b : Y ⟶ Spec (.of k)) (i : T ⟶ Y) [IsClosedImmersion i] [IsFinite (i ≫ b)]
    {F G : SmallEtaleAbelianSheaf Y} (t : F ⟶ G)
    (h : IsIso ((restr (jCompl i)).map t)) (q : ℕ) :
    Subsingleton ((cokernel t).H (q + 1)) := by sorry
