-- Prove2me | Theorems.hex_8c.hex_23.Thm_WeilConjectures_CurveTrace_Balanced_tensorComplex_isBounded
-- name    : WeilConjectures.CurveTrace.Balanced.tensorComplex_isBounded
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:52:03.423227+00:00
-- url     : https://prove2.me/theorems/8c23aa25-1474-510b-8a45-2f8a2d41e090
-- title:
--   The balanced tensor product of a bounded complex of right $A$-modules with a fixed left $A$-module is a bounded complex
-- statement:
--   Let $k$ be a commutative ring, $A$ a $k$-algebra (a ring, not necessarily commutative), $N$ a module over $k$ and over $A$, and $C$ a cochain complex, indexed by $\mathbb Z$, of right $A$-modules (modules over $A^{\mathrm{op}}$). Suppose $C$ is bounded in the sense of `IsBounded`.
--
--   Then the complex of $k$-modules `Balanced.tensorComplex k A N C`, obtained by tensoring $C$ termwise over $A$ with $N$, is bounded in the sense of `IsBounded`.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower

open CategoryTheory
open WeilConjectures.CurveTrace.Balanced
variable (k A N : Type) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
omit [IsScalarTower k A N]

theorem WeilConjectures.CurveTrace.Balanced.tensorComplex_isBounded {C : CochainComplex (ModuleCat Aᵐᵒᵖ) ℤ}
    (hC : WeilConjectures.CurveTrace.IsBounded C) : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.Balanced.tensorComplex k A N C) := by sorry
