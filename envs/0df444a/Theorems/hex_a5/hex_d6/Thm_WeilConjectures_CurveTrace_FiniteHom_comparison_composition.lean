-- Prove2me | Theorems.hex_a5.hex_d6.Thm_WeilConjectures_CurveTrace_FiniteHom_comparison_composition
-- name    : WeilConjectures.CurveTrace.FiniteHom.comparison_composition
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:53:22.151295+00:00
-- url     : https://prove2.me/theorems/a5d61ea3-ad48-5084-a4ea-1fc1380c0d97
-- title:
--   The comparison of the object of equivariant homomorphisms with its image under an additive left exact functor is compatible with composition of two such functors
-- statement:
--   Let $\mathcal C$, $\mathcal D$, $\mathcal E$ be abelian categories, $G$ a finite monoid, $M$ a finite abelian group, $\sigma\colon G\to\operatorname{End}(M)$ an additive action, and $F\colon\mathcal C\to\mathcal D$, $H\colon\mathcal D\to\mathcal E$ additive functors preserving finite limits. Let $A$ be an object of $\mathcal C$ with $G$-action. `FiniteHom.functor σ` sends an object with action to its object of additive equivariant maps from $M$, and `comparisonIso σ F A` is the isomorphism between $F$ of that object for $A$ and that object for $F(A)$.
--
--   Then $H$ applied to `comparisonIso σ F A`, followed by `comparisonIso σ H` of $F(A)$, equals `comparisonIso σ (F ⋙ H) A` followed by the image under `FiniteHom.functor σ` of the canonical isomorphism between the two ways of applying $F$ then $H$ to the object with action $A$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.CurveTrace.FiniteHom
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] comp_preservesFiniteLimits
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M)
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits H]

theorem WeilConjectures.CurveTrace.FiniteHom.comparison_composition (A : Action C G) :
    H.map (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫
        (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ H ((F.mapAction G).obj A)).hom =
      (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (F ⋙ H) A).hom ≫
        (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((Functor.mapActionComp G F H).hom.app A) := by sorry
