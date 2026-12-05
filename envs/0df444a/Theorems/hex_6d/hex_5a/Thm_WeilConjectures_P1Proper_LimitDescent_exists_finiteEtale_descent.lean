-- Prove2me | Theorems.hex_6d.hex_5a.Thm_WeilConjectures_P1Proper_LimitDescent_exists_finiteEtale_descent
-- name    : WeilConjectures.P1Proper.LimitDescent.exists_finiteEtale_descent
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:43.340785+00:00
-- url     : https://prove2.me/theorems/6d5a1b5c-a6d9-5628-9fd2-90a0d2931b2c
-- title:
--   Finite étale covers descend to a finitely generated algebra
-- statement:
--   Let $A$ be noetherian, $q:X\to\operatorname{Spec}A$ quasi-compact, quasi-separated and locally of finite type, $B$ an $A$-algebra and $X_B=X\times_AB$. Every finite étale $U\to X_B$ is the base change, along $X_B\to X_C$ given by an $A$-algebra map $\tau:C\to B$ with $C$ of finite type over $A$, of a finite étale $U_C\to X_C=X\times_AC$.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemmas 8.3, 8.10 and 10.1 (tags 01ZO, 07RP, 01ZM), p. 19–25. Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, henselian Noetherian G-ring case, p. 19–20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
universe u
set_option maxHeartbeats 1600000

theorem WeilConjectures.P1Proper.LimitDescent.exists_finiteEtale_descent {A B : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of A))
    [QuasiCompact q] [QuasiSeparated q] [LocallyOfFiniteType q]
    {X_B : Scheme.{u}} {pB : X_B ⟶ X} {sB : X_B ⟶ Spec (CommRingCat.of B)}
    (hB : IsPullback pB sB q (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    {U : Scheme.{u}} (G : U ⟶ X_B) [IsFinite G] [Etale G] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (_ : Algebra.FiniteType A C)
      (τ : C →ₐ[A] B) (X_C : Scheme.{u}) (pC : X_C ⟶ X) (sC : X_C ⟶ Spec (CommRingCat.of C)),
      IsPullback pC sC q (Spec.map (CommRingCat.ofHom (algebraMap A C))) ∧
      ∃ (ρ : X_B ⟶ X_C) (U_C : Scheme.{u}) (gC : U_C ⟶ X_C) (π : U ⟶ U_C),
        ρ ≫ pC = pB ∧ ρ ≫ sC = sB ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) ∧
        IsFinite gC ∧ Etale gC ∧ IsPullback π G gC ρ := by sorry
