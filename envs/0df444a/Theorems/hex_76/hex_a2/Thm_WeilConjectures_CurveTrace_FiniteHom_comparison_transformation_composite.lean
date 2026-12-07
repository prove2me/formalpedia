-- Prove2me | Theorems.hex_76.hex_a2.Thm_WeilConjectures_CurveTrace_FiniteHom_comparison_transformation_composite
-- name    : WeilConjectures.CurveTrace.FiniteHom.comparison_transformation_composite
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:50:10.52821+00:00
-- url     : https://prove2.me/theorems/76a23b47-60d5-50ca-bc70-425a2af7347b
-- title:
--   The comparison isomorphisms of the equivariant Hom functor with additive left exact functors are compatible with a natural transformation from a functor to a composite of two functors
-- statement:
--   Let $C$, $D$, $E$ be abelian categories, $G$ a finite monoid, $M$ a finite abelian group, $\sigma\colon G\to\operatorname{End}(M)$ a monoid homomorphism to the additive endomorphisms of $M$, $F\colon C\to D$, $T\colon C\to E$, $S\colon E\to D$ additive functors preserving finite limits, $\alpha\colon F\to S\circ T$ a natural transformation, and $A$ an object of $C$ with an action of $G$ (an object of `Action C G`). Write $\mathcal H$ for the functor `FiniteHom.functor σ` (the object of additive $G$-equivariant maps from $M$), and $\kappa_F$ for the isomorphism `FiniteHom.comparisonIso σ F A`$\colon F(\mathcal H(A))\cong\mathcal H(F(A))$.
--
--   Then the composite of $\alpha_{\mathcal H(A)}$, of $S(\kappa_T)$ and of `comparisonIso σ S` at $T(A)$ equals $\kappa_F$ followed by $\mathcal H$ applied to the composite of `FiniteHom.actionTransformation α A` with the component at $A$ of `Functor.mapActionComp G T S`.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_4f.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteHomNaturalTransformation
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
  (F : C ⥤ D) (T : C ⥤ E) (S : E ⥤ D)
  [F.Additive] [T.Additive] [S.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits T] [PreservesFiniteLimits S]
  (α : F ⟶ T ⋙ S) (A : Action C G)

theorem WeilConjectures.CurveTrace.FiniteHom.comparison_transformation_composite :
    (α.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫ S.map (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ T A).hom) ≫
        (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ S ((T.mapAction G).obj A)).hom =
      (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ F A).hom ≫ (WeilConjectures.CurveTrace.FiniteHom.functor σ).map
        (WeilConjectures.CurveTrace.FiniteHom.actionTransformation α A ≫ (Functor.mapActionComp G T S).hom.app A) := by sorry
