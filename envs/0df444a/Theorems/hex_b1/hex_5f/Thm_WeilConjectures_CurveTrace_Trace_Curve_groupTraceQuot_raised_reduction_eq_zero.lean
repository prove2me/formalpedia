-- Prove2me | Theorems.hex_b1.hex_5f.Thm_WeilConjectures_CurveTrace_Trace_Curve_groupTraceQuot_raised_reduction_eq_zero
-- name    : WeilConjectures.CurveTrace.Trace.Curve.groupTraceQuot_raised_reduction_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:50:00.353301+00:00
-- url     : https://prove2.me/theorems/b15fa8f9-e8ac-5cd2-a62b-1164eb08601c
-- title:
--   For $n\neq 0$ prime to $p$ and $d\neq 0$ with prime-to-$p$ part $d'$, an element killed by $d$ in the trace quotient of a group algebra over $\mathbb Z/(nd')$ reduces to zero over $\mathbb Z/n$
-- statement:
--   Let $p$ be a prime number, $d$ a nonzero natural number, $n$ a nonzero natural number coprime to $p$, and $H$ a group. Let $N=n\cdot d'$ be the raised level `raisedLevel p d n`, where $d'$ is the prime-to-$p$ part of $d$ (`ordCompl[p] d`). Let $x$ be an element of the trace quotient `CurveTrace.TraceQuot` of the group algebra $(\mathbb Z/N)[H]$ such that $d\cdot x=0$.
--
--   Then the image of $x$ in the trace quotient of $(\mathbb Z/n)[H]$, under `traceQuotMap` of the ring homomorphism induced by the reduction $\mathbb Z/N\to\mathbb Z/n$, is zero.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_e0.hex_c4.Def_WeilConjectures_CurveTrace_PerfectTraceQuotMap
import Definitions.hex_4d.hex_b8.Def_WeilConjectures_CurveTrace_TraceCurveCancellation
set_option autoImplicit false

open WeilConjectures.CurveTrace.Trace.Curve
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.CurveTrace.Trace.Curve.groupTraceQuot_raised_reduction_eq_zero
    (p d n : ℕ) [Fact p.Prime] [NeZero n] (hd : d ≠ 0) (hn : n.Coprime p)
    (H : Type) [Group H]
    (x : WeilConjectures.CurveTrace.TraceQuot (R := MonoidAlgebra (ZMod (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p d n)) H))
    (hx : d • x = 0) :
    WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom H
      (ZMod.castHom (dvd_mul_right n (ordCompl[p] d)) (ZMod n))) x = 0 := by sorry
