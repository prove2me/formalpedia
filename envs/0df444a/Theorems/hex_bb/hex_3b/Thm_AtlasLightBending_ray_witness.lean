-- Prove2me | Theorems.hex_bb.hex_3b.Thm_AtlasLightBending_ray_witness
-- name    : AtlasLightBending.ray_witness
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-29T17:15:19.370283+00:00
-- url     : https://prove2.me/theorems/bb3b4eae-eab1-588b-9f54-f6c6fd1ccaca
-- title:
--   An explicit incoming first-order null ray
-- statement:
--   For real $m,\gamma$ and $b>0$ set $A(s)=\operatorname{arsinh}(s/b)$ and $\rho(s)=\sqrt{b^2+s^2}$. The following perturbation solves the four linearized geodesic equations and the null condition on the whole real line:
--   $$
--   \xi(s)=\left(2mA(s),-\frac{(1+\gamma)m}{b}(s+\rho(s)),0,(1-\gamma)m A(s)\right).
--   $$
--   Its velocity perturbation and transverse displacement tend to zero at incoming infinity. For $m>0$ this gives examples for both the vacuum and the time-component-only branches.
-- source:
--   ATLAS Light Bending, source commit fe20d90a3bdc99e0e2e3745b5f08c0580272c0e9, demos/weak_field_light_bending/Solution.lean, line 99. Physical context: C. M. Will, The Confrontation between General Relativity and Experiment, Living Reviews in Relativity 17, 4 (2014), section on the deflection of light, https://doi.org/10.12942/lrr-2014-4.

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem AtlasLightBending.ray_witness :
  ∀ m γ b : ℝ, 0 < b →
    FirstOrderRay m γ b (rayWitness m γ b) ∧
    (∀ s : ℝ, HasDerivAt (fun t => Real.arsinh (t / b)) (1 / Real.sqrt (b ^ 2 + s ^ 2)) s ∧
      HasDerivAt (fun t => 1 / Real.sqrt (b ^ 2 + t ^ 2)) (-s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) s) ∧
    (∀ μ : Fin 4, Tendsto (fun s => vel (rayWitness m γ b) s μ) atBot (𝓝 0)) ∧
    Tendsto (fun s => rayWitness m γ b s 1) atBot (𝓝 0) ∧
    (0 < m → (∃ ξ : ℝ → Pt 4, FirstOrderRay m 1 b ξ) ∧ LinearVacuum m 1 ∧
      (∃ ξ : ℝ → Pt 4, FirstOrderRay m 0 b ξ)) := by sorry
