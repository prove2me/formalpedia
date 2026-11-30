-- Prove2me | Theorems.hex_59.hex_65.Thm_NullConeGravity_rank_ones_and_projected_density_of_cyclic_seed
-- name    : NullConeGravity.rank_ones_and_projected_density_of_cyclic_seed
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T03:58:05.756392+00:00
-- url     : https://prove2.me/theorems/59653448-2cf9-5d1b-8033-cc30d32f4255
-- title:
--   Null cone — Matrix units and projected preparations from a cyclic rank-one seed
-- statement:
--   Let $A$ be a represented unital star algebra on a complex Hilbert space. If a cyclic vector $\xi$ has $|\xi\rangle\langle\xi|$ in the algebra, every rank-one operator belongs to its operator-norm closure. For any bounded idempotent $P$ and nonzero vector $\psi$, the closure of the vectors $P a\psi$ for $a\in A$ is the range of $P$. This supplies a sufficient operator-level route to the density in Eq. (5.20) and to the rank-one step of Eqs. (5.47)–(5.48).
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eq. (5.20) and Eqs. (5.47)–(5.48), conditional operator lemma. https://arxiv.org/html/2611.34924v1#S5.E48

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Star.Subalgebra

open InnerProductSpace
open scoped Topology

theorem NullConeGravity.rank_ones_and_projected_density_of_cyclic_seed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H)
    (cyclic : DenseRange (fun a : A => (a : H →L[ℂ] H) ξ))
    (seed : rankOne ℂ ξ ξ ∈ A) :
    (∀ v w, rankOne ℂ v w ∈ closure (A : Set (H →L[ℂ] H))) ∧
    (∀ (P : H →L[ℂ] H), (∀ v, P (P v) = P v) → ∀ ψ : H, ψ ≠ 0 →
      closure (Set.range (fun a : A => P ((a : H →L[ℂ] H) ψ))) = Set.range P) := by sorry
