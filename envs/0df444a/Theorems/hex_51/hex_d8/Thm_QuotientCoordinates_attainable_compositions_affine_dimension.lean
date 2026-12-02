-- Prove2me | Theorems.hex_51.hex_d8.Thm_QuotientCoordinates_attainable_compositions_affine_dimension
-- name    : QuotientCoordinates.attainable_compositions_affine_dimension
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T14:58:33.804155+00:00
-- url     : https://prove2.me/theorems/51d825d6-c9a5-5bae-bd60-e7fa367df458
-- title:
--   Affine dimension of attainable matrices under prescribed quotient coordinates
-- statement:
--   Let $B$ be a subspace of a finite-dimensional vector space $U$ over a field $K$, let $V:K^k\to U$ have independent columns modulo $B$, and let $A:K^n\to U$. Put $W=B+\operatorname{im}V$ and let $r$ be the rank of $A$ after projection to $U/W$. The matrices $LA$ obtained with $L(B)=0$ and $LV=I_k$ form a nonempty affine space of dimension $kr$.
--
--   The statement identifies a feasible origin and a single direction subspace that characterizes all attainable matrices, including the case $r=0$.
-- source:
--   Quotient-coordinate certificate classification, 29 November 2026, dimension of the attainable matrix family.

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
open LinearMap

theorem QuotientCoordinates.attainable_compositions_affine_dimension :
  ∀ (K U : Type) [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (k n : ℕ) (B : Submodule K U) (V : (Fin k → K) →ₗ[K] U)
    (A : (Fin n → K) →ₗ[K] U), Function.Injective (B.mkQ.comp V) →
    let W := B ⊔ LinearMap.range V
    let r := Module.finrank K (LinearMap.range (W.mkQ.comp A))
    ∃ (L₀ : U →ₗ[K] (Fin k → K)) (D : Submodule K ((Fin n → K) →ₗ[K] (Fin k → K))),
      B ≤ LinearMap.ker L₀ ∧ L₀.comp V = LinearMap.id ∧ Module.finrank K D = k*r ∧
      ∀ M : (Fin n → K) →ₗ[K] (Fin k → K),
        (∃ L : U →ₗ[K] (Fin k → K), B ≤ LinearMap.ker L ∧ L.comp V = LinearMap.id ∧ L.comp A = M) ↔
        M-L₀.comp A ∈ D := by sorry
