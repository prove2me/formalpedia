-- Prove2me | Theorems.hex_4d.hex_7e.Thm_WeilConjectures_CurveTrace_altTrace_eq_of_homotopyEquiv
-- name    : WeilConjectures.CurveTrace.altTrace_eq_of_homotopyEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:53:16.288649+00:00
-- url     : https://prove2.me/theorems/4d7e93df-68bc-5865-b305-5e55c097baad
-- title:
--   Endomorphisms of two bounded complexes of finite projective modules that correspond up to homotopy under a homotopy equivalence have the same alternating trace
-- statement:
--   Let $R$ be a ring, $C$ and $D$ cochain complexes of $R$-modules indexed by $\mathbb Z$, both bounded (`CurveTrace.IsBounded`) and with finite projective terms, $e$ a homotopy equivalence between $C$ and $D$, with direct morphism $e\colon C\to D$, and $\varphi\colon C\to C$, $\psi\colon D\to D$ morphisms of complexes such that $\psi\circ e$ and $e\circ\varphi$ are homotopic.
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
variable [∀ n, Module.Finite R (D.X n)] [∀ n, Module.Projective R (D.X n)]

theorem WeilConjectures.CurveTrace.altTrace_eq_of_homotopyEquiv (e : HomotopyEquiv C D) {φ : C ⟶ C} {ψ : D ⟶ D}
    (h : Homotopy (e.hom ≫ ψ) (φ ≫ e.hom)) (hC : WeilConjectures.CurveTrace.IsBounded C) (hD : WeilConjectures.CurveTrace.IsBounded D) :
    WeilConjectures.CurveTrace.altTrace φ = WeilConjectures.CurveTrace.altTrace ψ := by sorry
