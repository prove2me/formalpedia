-- Prove2me | Theorems.hex_8a.hex_c7.Thm_WeilConjectures_CurveTrace_GroupScalarChange_groupScalarUnitSemilinear_eq_zero_iff
-- name    : WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear_eq_zero_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:54:00.063749+00:00
-- url     : https://prove2.me/theorems/8ac7aca2-896f-5400-94d6-b2fe19a657f6
-- title:
--   For $m\mid n$, an element of a $(\mathbb Z/n)[G]$-module maps to zero in its extension of scalars to $(\mathbb Z/m)[G]$ if and only if it is a multiple of $m$
-- statement:
--   Let $m$ and $n$ be natural numbers with $m\mid n$, $G$ a monoid, $N$ a module over $(\mathbb Z/n)[G]$ and $x$ an element of $N$.
--
--   Then the image of $x$ under the semilinear map `groupScalarUnitSemilinear h G N`, from $N$ to its extension of scalars to $(\mathbb Z/m)[G]$, is zero if and only if there is $y\in N$ with $m\cdot y=x$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuotSMulTop
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_cd.hex_0c.Def_WeilConjectures_CurveTrace_PerfectZModGroupSemilinearMap
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m n : ℕ} (h : m ∣ n)
open WeilConjectures.CurveTrace.GroupScalarChange
variable (G : Type) [Monoid G] (N : ModuleCat.{1} (MonoidAlgebra (ZMod n) G))

theorem WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear_eq_zero_iff (x : N) :
    WeilConjectures.CurveTrace.GroupScalarChange.groupScalarUnitSemilinear h G N x = 0 ↔ ∃ y : N, m • y = x := by sorry
