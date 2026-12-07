-- Prove2me | Theorems.hex_56.hex_54.Thm_WeilConjectures_CurveTrace_hsTrace_eq_sum_diagonal_blocks
-- name    : WeilConjectures.CurveTrace.hsTrace_eq_sum_diagonal_blocks
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:59:43.290623+00:00
-- url     : https://prove2.me/theorems/5654fef9-c595-5570-9f6e-7f1e9b5fc4ed
-- title:
--   The Hattori–Stallings trace of an endomorphism of a finite projective module decomposed by finitely many finite projective pieces is the sum of the traces of its diagonal blocks
-- statement:
--   Let $R$ be a ring, $B$ a finite projective $R$-module, $\iota$ a finite index type, $(P_i)_{i\in\iota}$ a family of $R$-modules (each an abelian group with an $R$-module structure) that are finite and projective, and $j_i\colon P_i\to B$, $p_i\colon B\to P_i$ $R$-linear maps with $\sum_ij_i\circ p_i=\mathrm{id}_B$. Let $b$ be an $R$-linear endomorphism of $B$.
--
--   Then the Hattori–Stallings trace of $b$ (`hsTrace`, in $R/[R,R]$) equals $\sum_i$ of the Hattori–Stallings traces of the endomorphisms $p_i\circ b\circ j_i$ of $P_i$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
set_option autoImplicit false

set_option autoImplicit false
open LinearMap
open scoped DirectSum
open WeilConjectures.CurveTrace
variable {R B : Type*} [Ring R] [AddCommGroup B] [Module R B]
  [Module.Finite R B] [Module.Projective R B]
variable {ι : Type*} [Fintype ι] (P : ι → Type*)
  [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
  (j : ∀ i, P i →ₗ[R] B) (p : ∀ i, B →ₗ[R] P i)
  (hid : ∑ i, (j i).comp (p i) = LinearMap.id)
include hid

theorem WeilConjectures.CurveTrace.hsTrace_eq_sum_diagonal_blocks (b : B →ₗ[R] B) :
    WeilConjectures.CurveTrace.hsTrace b = ∑ i, WeilConjectures.CurveTrace.hsTrace (((p i).comp b).comp (j i)) := by sorry
