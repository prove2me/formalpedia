-- Prove2me | Theorems.hex_5a.hex_02.Thm_WeilConjectures_Etale_exists_compositeModel
-- name    : WeilConjectures.Etale.exists_compositeModel
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:04.120155+00:00
-- url     : https://prove2.me/theorems/5a0249ff-dc3c-5431-80fc-db1cd3263fa5
-- title:
--   A model of $f$ induces a model of a chart over $f$ compatible with the standard model of affine space
-- statement:
--   Let $K$ be a field, $A$ a finitely generated $K$-algebra, $X$ Noetherian, $f:X\to\operatorname{Spec}A$ with a model $c$ whose proper part is locally projective over $K$ (and of finite type over $K$), and $x:X\to\mathbb A^n_A$ with $\pi\circ x=f$. Let $D$ be the standard model of $\mathbb A^n_A\to\operatorname{Spec}A$ (`relativePolynomialModel`). Then there is a model $c_x$ of $x$ with locally projective proper part such that $c.p\circ c.j=D.p\circ D.j\circ c_x.p\circ c_x.j$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.42.6 (tag 01W5, a closed immersion is proper), p. 95; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.44.9 (tag 02V6, base change of a locally projective morphism), p. 103. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialModel

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.exists_compositeModel {K : Type} [Field K] (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (n : ℕ) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {f : X ⟶ Spec (.of A)}
    (c : Model f) (hc : LocallyProjective K c.p) [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType ((relativePolynomialModel K A n).p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (x : X ⟶ Spec (.of (MvPolynomial (Fin n) A))) (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) = f) :
    ∃ cx : Model x, LocallyProjective K cx.p ∧ c.j ≫ c.p = ((cx.j ≫ cx.p) ≫ (relativePolynomialModel K A n).j) ≫ (relativePolynomialModel K A n).p := by sorry
