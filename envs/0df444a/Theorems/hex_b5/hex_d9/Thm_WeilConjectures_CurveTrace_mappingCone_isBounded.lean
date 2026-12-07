-- Prove2me | Theorems.hex_b5.hex_d9.Thm_WeilConjectures_CurveTrace_mappingCone_isBounded
-- name    : WeilConjectures.CurveTrace.mappingCone_isBounded
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:59:53.872958+00:00
-- url     : https://prove2.me/theorems/b5d97dbb-a84b-52c2-b70f-cb6b02fb9050
-- title:
--   The mapping cone of a morphism between bounded cochain complexes of modules is bounded
-- statement:
--   Let $R$ be a ring, $K$ and $L$ cochain complexes of $R$-modules indexed by $\mathbb Z$, both bounded in the sense of `IsBounded`, and $f\colon K\to L$ a morphism of complexes.
--
--   Then the mapping cone of $f$ is bounded in the sense of `IsBounded`.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex
open WeilConjectures.CurveTrace
variable {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat R) ℤ} (f : K ⟶ L)

theorem WeilConjectures.CurveTrace.mappingCone_isBounded (hK : WeilConjectures.CurveTrace.IsBounded K) (hL : WeilConjectures.CurveTrace.IsBounded L) : WeilConjectures.CurveTrace.IsBounded (mappingCone f) := by sorry
