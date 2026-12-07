-- Prove2me | Theorems.hex_a6.hex_28.Thm_WeilConjectures_CurveTrace_altTrace_eq_freeHomology_zero_one_two
-- name    : WeilConjectures.CurveTrace.altTrace_eq_freeHomology_zero_one_two
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:54:33.537533+00:00
-- url     : https://prove2.me/theorems/a628c9e9-5be1-5cfc-a2ad-84cb55ad4e58
-- title:
--   For a bounded complex of finite projective modules with finite free cohomology in degrees $0$, $1$, $2$ only, the alternating trace of an endomorphism is computed on cohomology
-- statement:
--   Let $R$ be a commutative ring and $C$ a cochain complex of $R$-modules indexed by $\mathbb Z$ which is bounded (`CurveTrace.IsBounded`), whose terms are finite and projective and whose cohomology modules are finite and free. Let $\varphi\colon C\to C$ be a morphism of complexes, and suppose that $H^q(C)$ is zero (a subsingleton) for every integer $q$ with $q<0$ or $q>2$.
--
--   Then the image under `CurveTrace.traceQuotAddEquiv` of the alternating trace `CurveTrace.altTrace φ` equals
--   $$\operatorname{tr}\bigl(H^0(\varphi)\bigr)-\operatorname{tr}\bigl(H^1(\varphi)\bigr)+\operatorname{tr}\bigl(H^2(\varphi)\bigr),$$
--   the traces being those of $R$-linear endomorphisms (`LinearMap.trace`).
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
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
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
set_option autoImplicit false

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] (C : CochainComplex (ModuleCat R) ℤ)
  [∀ q, Module.Projective R (C.X q)] [∀ q, Module.Finite R (C.X q)]
  [∀ q, Module.Free R (C.homology q)] [∀ q, Module.Finite R (C.homology q)]

theorem WeilConjectures.CurveTrace.altTrace_eq_freeHomology_zero_one_two (hC : WeilConjectures.CurveTrace.IsBounded C) (φ : C ⟶ C)
    (hz : ∀ q : ℤ, q < 0 ∨ 2 < q → Subsingleton (C.homology q)) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace φ) =
      LinearMap.trace R (C.homology 0) (homologyMap φ 0).hom -
        LinearMap.trace R (C.homology 1) (homologyMap φ 1).hom +
          LinearMap.trace R (C.homology 2) (homologyMap φ 2).hom := by sorry
