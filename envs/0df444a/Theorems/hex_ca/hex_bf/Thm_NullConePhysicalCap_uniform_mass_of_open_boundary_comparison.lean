-- Prove2me | Theorems.hex_ca.hex_bf.Thm_NullConePhysicalCap_uniform_mass_of_open_boundary_comparison
-- name    : NullConePhysicalCap.uniform_mass_of_open_boundary_comparison
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T23:21:52.61663+00:00
-- url     : https://prove2.me/theorems/cabfc205-8037-47e7-80ad-49f0992d0ab4
-- title:
--   Uniform cap mass from a dense family of open preparations
-- statement:
--   A bound on the cap norm by integrated squared open overlaps on a dense family extends to the full Hilbert space. If $m$ is a positive cap-weight floor and the comparison has constants $B\ge0$ and $0\le\varepsilon<m$, every finite orthonormal cut has total cap mass at most $Bm/(m-\varepsilon)$.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E30

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace NullConePhysicalCap

theorem uniform_mass_of_open_boundary_comparison
    {H K Y I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [MeasurableSpace Y]
    (C : H →L[ℂ] K) (q : I → H) (dense : Dense (Set.range q))
    (e : J → H) (orth : Orthonormal ℂ e)
    (π : Measure Y) [IsProbabilityMeasure π] (v : Y → H)
    (unit : ∀ᵐ y ∂π, ‖v y‖ ≤ 1)
    (intV : Integrable (fun y => ‖v y‖ ^ 2) π)
    (intQ : ∀ x : H, Integrable (fun y => ‖inner ℂ x (v y)‖ ^ 2) π)
    {B ε m : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hεm : ε < m)
    (floor : ∀ j, m ≤ ‖C (e j)‖ ^ 2)
    (mixed : ∀ i, ‖C (q i)‖ ^ 2 ≤
      B * (∫ y, ‖inner ℂ (q i) (v y)‖ ^ 2 ∂π) + ε * ‖q i‖ ^ 2) :
    ∀ P : Finset J, (∑ j ∈ P, ‖C (e j)‖ ^ 2) ≤ B * m / (m - ε) := by sorry

end NullConePhysicalCap
