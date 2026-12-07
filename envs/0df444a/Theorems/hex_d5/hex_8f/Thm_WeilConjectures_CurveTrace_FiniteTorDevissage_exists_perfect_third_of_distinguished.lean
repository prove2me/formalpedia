-- Prove2me | Theorems.hex_d5.hex_8f.Thm_WeilConjectures_CurveTrace_FiniteTorDevissage_exists_perfect_third_of_distinguished
-- name    : WeilConjectures.CurveTrace.FiniteTorDevissage.exists_perfect_third_of_distinguished
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:52:20.183773+00:00
-- url     : https://prove2.me/theorems/d58f930d-a840-5f66-b155-519655799c83
-- title:
--   In a distinguished triangle of the derived category of modules over a ring whose first two vertices are represented by bounded complexes of finite projective modules, so is the third vertex
-- statement:
--   Let $R$ be a ring, $K$ and $L$ cochain complexes of $R$-modules indexed by $\mathbb Z$, both bounded (`CurveTrace.IsBounded`) and with finite projective terms. Let $T$ be a triangle of the derived category of $R$-modules that is distinguished, $e_K$ an isomorphism between the image of $K$ and the first vertex of $T$, and $e_L$ an isomorphism between the image of $L$ and the second vertex of $T$.
--
--   Then there is a cochain complex $P$ of $R$-modules, bounded and with finite projective terms, whose image in the derived category is isomorphic to the third vertex of $T$, and such that for every integer $a$, if $K$ is strictly $\ge a+1$ and $L$ is strictly $\ge a$, then $P$ is strictly $\ge a$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
set_option autoImplicit false

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex CochainComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {R : Type u} [Ring R]
  {K L : CochainComplex (ModuleCat.{v} R) ℤ}
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem WeilConjectures.CurveTrace.FiniteTorDevissage.exists_perfect_third_of_distinguished
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)]
    [∀ i, Module.Finite R (L.X i)] [∀ i, Module.Projective R (L.X i)]
    (hK : WeilConjectures.CurveTrace.IsBounded K) (hL : WeilConjectures.CurveTrace.IsBounded L)
    (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distTriang (DerivedCategory (ModuleCat.{v} R)))
    (eK : DerivedCategory.Q.obj K ≅ T.obj₁)
    (eL : DerivedCategory.Q.obj L ≅ T.obj₂) :
    ∃ (P : CochainComplex (ModuleCat.{v} R) ℤ),
      WeilConjectures.CurveTrace.IsBounded P ∧ (∀ i, Module.Finite R (P.X i)) ∧
        (∀ i, Module.Projective R (P.X i)) ∧
          (∀ a : ℤ, K.IsStrictlyGE (a + 1) → L.IsStrictlyGE a → P.IsStrictlyGE a) ∧
          Nonempty (DerivedCategory.Q.obj P ≅ T.obj₃) := by sorry
