-- Prove2me | Theorems.hex_86.hex_bd.Thm_NullConeGravity_clock_admission_and_projected_density
-- name    : NullConeGravity.clock_admission_and_projected_density
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:07:58.723488+00:00
-- url     : https://prove2.me/theorems/86bdc740-78ae-56d2-978d-c25dd50ab9f4
-- title:
--   Null cone Eq. (5.20) — Strict admission and density of projected preparations
-- statement:
--   If the proposed Gaussian has squared overlap with a unit witness greater than the witness leakage budget, its projection into the clock window is nonzero. Normalize it to $\psi$. With a cyclic rank-one seed in the represented star algebra, the vectors obtained by applying that algebra to $\psi$ and projecting back into the window are dense in the window. The leakage, overlap, and represented projection are assumptions on the same Hilbert space.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eq. (5.20), conditional operator theorem. https://arxiv.org/html/2611.34924v1#S5.E20

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

open InnerProductSpace
open scoped Topology

theorem NullConeGravity.clock_admission_and_projected_density {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (ξ : H)
    (cyclic : DenseRange (fun a : A => (a : H →L[ℂ] H) ξ))
    (rankOneSeed : rankOne ℂ ξ ξ ∈ A)
    (window : Submodule ℂ H) [window.HasOrthogonalProjection]
    (Ω witness : H) (hΩ : ‖Ω‖ = 1) (hw : ‖witness‖ = 1)
    (energy : ℝ) (leakage : ‖windowᗮ.starProjection witness‖ ^ 2 ≤ energy)
    (strict : energy < ‖inner ℂ witness Ω‖ ^ 2) :
    let ψ := ((‖window.starProjection Ω‖ : ℂ)⁻¹) • window.starProjection Ω
    ‖ψ‖ = 1 ∧ ψ ∈ window ∧
    closure (Set.range (fun a : A => window.starProjection ((a : H →L[ℂ] H) ψ))) =
      (window : Set H) := by sorry
