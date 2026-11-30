-- Prove2me | Theorems.hex_c8.hex_0b.Thm_AtlasLightBending_ray_first_variation
-- name    : AtlasLightBending.ray_first_variation
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-29T17:14:43.769438+00:00
-- url     : https://prove2.me/theorems/c80b7110-535a-5fd6-839b-194af2d7de91
-- title:
--   First variation of the geodesic and null equations along a moving ray
-- statement:
--   For $b>0$ take $q_0(s)=(s,b,0,s)$ and $k=(1,0,0,1)$. For any twice continuously differentiable perturbation $\xi$, set $q_\varepsilon=q_0+\varepsilon\xi$. The geodesic and null residuals vanish at zero field strength. Their first derivatives along the moving path are
--   $$
--   \xi^{\mu\prime\prime}+\Gamma^{(1)\mu}_{\alpha\beta}(q_0)k^\alpha k^\beta,
--   \qquad h(q_0)(k,k)+2\eta(k,\xi').
--   $$
--   The theorem computes all four connection contractions and characterizes first-order null rays by the vanishing of these derivatives.
-- source:
--   ATLAS Light Bending, source commit fe20d90a3bdc99e0e2e3745b5f08c0580272c0e9, demos/weak_field_light_bending/Solution.lean, line 70. Physical context: C. M. Will, The Confrontation between General Relativity and Experiment, Living Reviews in Relativity 17, 4 (2014), section on the deflection of light, https://doi.org/10.12942/lrr-2014-4.

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem AtlasLightBending.ray_first_variation :
  ∀ m γ b : ℝ, 0 < b →
    (∀ s : ℝ, (∀ μ : Fin 4, vel (q0 b) s μ = kVec μ) ∧ (∀ μ : Fin 4, acc (q0 b) s μ = 0) ∧
      rad (q0 b s) = Real.sqrt (b ^ 2 + s ^ 2) ∧ 0 < rad (q0 b s)) ∧
    (∑ α : Fin 4, ∑ β : Fin 4, eta 3 α β * kVec α * kVec β = 0) ∧
    (∀ s : ℝ,
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 0 α β (q0 b s) * kVec α * kVec β =
        2 * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 1 α β (q0 b s) * kVec α * kVec β =
        (1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 2 α β (q0 b s) * kVec α * kVec β = 0 ∧
      ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 3 α β (q0 b s) * kVec α * kVec β =
        (1 - γ) * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) ∧
    ∀ ξ : ℝ → Pt 4, ContDiff ℝ 2 ξ →
      (∀ s : ℝ,
        (∀ μ : Fin 4, rayE m γ b ξ 0 s μ = 0) ∧
        rayN m γ b ξ 0 s = 0 ∧
        (∀ μ : Fin 4, HasDerivAt (fun ε => rayE m γ b ξ ε s μ)
          (acc ξ s μ + ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ μ α β (q0 b s) * kVec α * kVec β) 0) ∧
        HasDerivAt (fun ε => rayN m γ b ξ ε s)
          (∑ α : Fin 4, ∑ β : Fin 4, hPert m γ α β (q0 b s) * kVec α * kVec β +
            2 * ∑ α : Fin 4, ∑ β : Fin 4, eta 3 α β * kVec α * vel ξ s β) 0) ∧
      (FirstOrderRay m γ b ξ ↔
        (∀ s : ℝ, ∀ μ : Fin 4, deriv (fun ε => rayE m γ b ξ ε s μ) 0 = 0) ∧
        (∀ s : ℝ, deriv (fun ε => rayN m γ b ξ ε s) 0 = 0)) := by sorry
