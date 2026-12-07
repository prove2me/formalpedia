-- Prove2me | Theorems.hex_6a.hex_83.Thm_WeilConjectures_TraceFormula_Noether_exists_factor_fixedField
-- name    : WeilConjectures.TraceFormula.Noether.exists_factor_fixedField
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:52:02.484482+00:00
-- url     : https://prove2.me/theorems/6a83a876-cda8-5b5f-8da2-62d8915e128c
-- title:
--   A point fixed by a field endomorphism factors through the spectrum of the fixed field
-- statement:
--   Let $\varphi$ be an endomorphism of a field $K$ and $x:\operatorname{Spec}K\to X$ a morphism of schemes with $x\circ\operatorname{Spec}\varphi=x$. Then $x$ factors through $\operatorname{Spec}K\to\operatorname{Spec}K^\varphi$, where $K^\varphi$ is the fixed field of $\varphi$.
-- source:
--   Auxiliary lemma of this formalization (algebraic geometry, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_34.hex_9c.Def_WeilConjectures_TraceFormula_NoetherFixedDescent

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Noether
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.TraceFormula.Noether.exists_factor_fixedField {K : Type} [Field K] (φ : K →+* K) {X : Scheme.{0}}
    (x : Spec (.of K) ⟶ X) (hx : Spec.map (CommRingCat.ofHom φ) ≫ x = x) :
    ∃ y : Spec (.of (fixedField φ)) ⟶ X,
      Spec.map (CommRingCat.ofHom (fixedField φ).subtype) ≫ y = x := by sorry
