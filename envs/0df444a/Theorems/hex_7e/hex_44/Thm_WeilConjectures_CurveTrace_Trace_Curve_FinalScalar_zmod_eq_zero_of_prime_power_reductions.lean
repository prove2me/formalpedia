-- Prove2me | Theorems.hex_7e.hex_44.Thm_WeilConjectures_CurveTrace_Trace_Curve_FinalScalar_zmod_eq_zero_of_prime_power_reductions
-- name    : WeilConjectures.CurveTrace.Trace.Curve.FinalScalar.zmod_eq_zero_of_prime_power_reductions
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:54:12.804765+00:00
-- url     : https://prove2.me/theorems/7e44f0d3-a8a2-5d9c-8a55-4fc01a339c67
-- title:
--   An element of $\mathbb Z/n$, $n\neq0$, is zero if its reductions modulo all prime powers dividing $n$ are zero
-- statement:
--   Let $n\ne0$ be a natural number and $x$ an element of $\mathbb Z/n$. Suppose that for every prime $\ell$ and every natural number $\nu$ such that $\ell^{\nu+1}$ divides $n$, the reduction of $x$ in $\mathbb Z/\ell^{\nu+1}$ is zero.
--
--   Then $x=0$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Finiteness.Projective
set_option autoImplicit false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
open scoped BigOperators
variable {A B : Type*} [CommRing A] [CommRing B]
  (G : Type*) [Group G] [Fintype G]

theorem WeilConjectures.CurveTrace.Trace.Curve.FinalScalar.zmod_eq_zero_of_prime_power_reductions (n : ℕ) [NeZero n] (x : ZMod n)
    (hx : ∀ (ℓ ν : ℕ) (_ : ℓ.Prime) (hdiv : ℓ ^ (ν + 1) ∣ n),
      ZMod.castHom hdiv (ZMod (ℓ ^ (ν + 1))) x = 0) : x = 0 := by sorry
