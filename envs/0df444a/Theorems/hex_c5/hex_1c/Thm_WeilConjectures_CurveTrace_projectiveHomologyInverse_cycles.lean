-- Prove2me | Theorems.hex_c5.hex_1c.Thm_WeilConjectures_CurveTrace_projectiveHomologyInverse_cycles
-- name    : WeilConjectures.CurveTrace.projectiveHomologyInverse_cycles
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:59:58.718028+00:00
-- url     : https://prove2.me/theorems/c51c9042-a5f8-55f2-a372-ea0ac0d21a73
-- title:
--   For a complex of projective modules with projective cohomology, the inverse of a homotopy equivalence given by the chosen inclusion of its cohomology induces on cycles to the projection to cohomology
-- statement:
--   Let $R$ be a ring and $C$ a cochain complex of $R$-modules indexed by $\mathbb Z$ whose terms are projective and whose cohomology modules are projective. Let $e$ be a homotopy equivalence between the complex `projectiveHomologyComplex C` (the cohomology of $C$ with zero differentials) and $C$, whose direct morphism is `projectiveHomologyInclusion C`, and $q$ an integer.
--
--   Then the inclusion of the cycles of degree $q$ of $C$ into $C^q$, followed by the degree-$q$ component of the inverse morphism of $e$, is the projection of the cycles onto the cohomology $H^q(C)$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_8f.hex_0f.Def_WeilConjectures_CurveTrace_PerfectProjectiveHomology
set_option autoImplicit false

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type*} [Ring R] (C : CochainComplex (ModuleCat R) ℤ)
  [∀ q, Module.Projective R (C.X q)] [∀ q, Module.Projective R (C.homology q)]
variable (e : HomotopyEquiv (WeilConjectures.CurveTrace.projectiveHomologyComplex C) C)
  (he : e.hom = WeilConjectures.CurveTrace.projectiveHomologyInclusion C)
include he

theorem WeilConjectures.CurveTrace.projectiveHomologyInverse_cycles (q : ℤ) :
    C.iCycles q ≫ e.inv.f q = C.homologyπ q := by sorry
