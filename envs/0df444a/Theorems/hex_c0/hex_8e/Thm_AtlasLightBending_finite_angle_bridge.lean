-- Prove2me | Theorems.hex_c0.hex_8e.Thm_AtlasLightBending_finite_angle_bridge
-- name    : AtlasLightBending.finite_angle_bridge
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-29T17:14:43.678991+00:00
-- url     : https://prove2.me/theorems/c08ed65f-0351-592b-bf61-3842de8efae9
-- title:
--   Finite-path direction angle and transverse velocity variation
-- statement:
--   For a differentiable perturbation $\xi$ take $q_\varepsilon=q_0+\varepsilon\xi$ and the signed chart direction $\theta_\varepsilon(s)=\arctan(q_\varepsilon^{1\prime}/q_\varepsilon^{3\prime})$. The denominator is one at zero field strength and stays nonzero nearby for fixed $s$. At fixed path length,
--   $$
--   \left.\partial_\varepsilon[\theta_\varepsilon(-L)-\theta_\varepsilon(L)]\right|_0
--   =\xi^{1\prime}(-L)-\xi^{1\prime}(L).
--   $$
--   This identifies the angular meaning of the transverse observable.
-- source:
--   ATLAS Light Bending, source commit fe20d90a3bdc99e0e2e3745b5f08c0580272c0e9, demos/weak_field_light_bending/Solution.lean, line 112. Physical context: C. M. Will, The Confrontation between General Relativity and Experiment, Living Reviews in Relativity 17, 4 (2014), section on the deflection of light, https://doi.org/10.12942/lrr-2014-4.

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem AtlasLightBending.finite_angle_bridge :
  ∀ b : ℝ, ∀ ξ : ℝ → Pt 4, Differentiable ℝ ξ → ∀ s L : ℝ,
    vel (qFam b ξ 0) s 3 = 1 ∧
    (∀ᶠ ε in 𝓝 (0 : ℝ), vel (qFam b ξ ε) s 3 ≠ 0) ∧
    rayAngle b ξ 0 s = 0 ∧
    HasDerivAt (fun ε => rayAngle b ξ ε s) (vel ξ s 1) 0 ∧
    HasDerivAt (fun ε => angleDiff b ξ ε L) (deflD ξ L) 0 := by sorry
