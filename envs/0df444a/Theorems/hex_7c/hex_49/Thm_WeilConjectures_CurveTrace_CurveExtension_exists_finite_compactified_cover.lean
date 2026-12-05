-- Prove2me | Theorems.hex_7c.hex_49.Thm_WeilConjectures_CurveTrace_CurveExtension_exists_finite_compactified_cover
-- name    : WeilConjectures.CurveTrace.CurveExtension.exists_finite_compactified_cover
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:32.514216+00:00
-- url     : https://prove2.me/theorems/7c49fc6c-9f16-5aa8-b8bc-c3fe498228b6
-- title:
--   A dominant cover of an open of a proper curve extends to a finite map of proper curves
-- statement:
--   Let $k$ be perfect and infinite, $X$ integral and proper smooth of relative dimension $1$ over $k$ (universe $0$), $j:U\to X$ an open immersion and $p:Y\to U$ dominant with $Y$ an integral separated smooth curve over $k$. There are a proper smooth integral curve $C$ over $k$, an open immersion $a:Y\to C$ with boundary finite over $k$, and a finite $f:C\to X$ over $k$ with $f\circ a=j\circ p$.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 43.6 (tag 0BXW): a reduced separated scheme of finite type of dimension $\le1$ has a projective compactification with finitely many boundary points, whose local rings are discrete valuation rings, p. 92. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
variable {Y U X : Scheme.{0}} [IsIntegral Y] [IsIntegral U] [IsIntegral X]
  {k : Type} [Field k] [PerfectField k] [Infinite k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j] (p : Y ⟶ U) [IsDominant p]
  [SmoothOfRelativeDimension 1 (p ≫ j ≫ c)] [IsSeparated (p ≫ j ≫ c)]

theorem WeilConjectures.CurveTrace.CurveExtension.exists_finite_compactified_cover :
    ∃ (C : Scheme.{0}) (d : C ⟶ Spec (CommRingCat.of k)) (a : Y ⟶ C) (f : C ⟶ X),
      IsIntegral C ∧ IsProper d ∧ SmoothOfRelativeDimension 1 d ∧ IsOpenImmersion a ∧
      a ≫ d = p ≫ j ≫ c ∧ f ≫ c = d ∧ a ≫ f = p ≫ j ∧ IsFinite f ∧
      ∃ (Z : Scheme.{0}) (i : Z ⟶ C), IsClosedImmersion i ∧
        Set.range i = (Set.range a)ᶜ ∧ IsFinite (i ≫ d) := by sorry
