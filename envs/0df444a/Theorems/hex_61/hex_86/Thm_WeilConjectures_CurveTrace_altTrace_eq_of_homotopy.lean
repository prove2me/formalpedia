-- Prove2me | Theorems.hex_61.hex_86.Thm_WeilConjectures_CurveTrace_altTrace_eq_of_homotopy
-- name    : WeilConjectures.CurveTrace.altTrace_eq_of_homotopy
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:51:10.23217+00:00
-- url     : https://prove2.me/theorems/61860ad8-33c4-57f7-b6d1-5eaf94f73d0b
-- title:
--   Homotopic endomorphisms of a bounded complex of finite projective modules over a ring have the same alternating trace
-- statement:
--   Let $R$ be a ring, $C$ a cochain complex of $R$-modules indexed by $\mathbb Z$ whose terms are finite and projective and which is bounded (`CurveTrace.IsBounded`), and $\varphi,\psi\colon C\to C$ morphisms of complexes with a homotopy between them.
--
--   Then the alternating traces `CurveTrace.altTrace φ` and `CurveTrace.altTrace ψ` are equal.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
set_option autoImplicit false

open CategoryTheory HomologicalComplex
open WeilConjectures.CurveTrace
variable {R : Type*} [Ring R]
variable {C D : CochainComplex (ModuleCat R) ℤ}
variable [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]

theorem WeilConjectures.CurveTrace.altTrace_eq_of_homotopy (hC : WeilConjectures.CurveTrace.IsBounded C) {φ ψ : C ⟶ C} (h : Homotopy φ ψ) :
    WeilConjectures.CurveTrace.altTrace φ = WeilConjectures.CurveTrace.altTrace ψ := by sorry
