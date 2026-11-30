-- Prove2me | Theorems.hex_a3.hex_94.Thm_AtlasLightBending_half_model_comparison
-- name    : AtlasLightBending.half_model_comparison
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-29T17:14:42.733443+00:00
-- url     : https://prove2.me/theorems/a39408d2-2bd4-5dcb-a4c8-27b1c92ce663
-- title:
--   The half-deflection model and its failure of linearized vacuum
-- statement:
--   For $m>0$ and $b>0$ consider the time-component-only perturbation $\gamma=0$. First-order null rays exist and each has
--   $$
--   \lim_{L\to\infty}D_\xi(L)=\frac{2m}{b}.
--   $$
--   The linearized vacuum condition fails for this model. Within the same metric family the half-value is excluded for any first-order ray subject to that condition. The comparison identifies the contribution of the spatial perturbation in this family.
-- source:
--   ATLAS Light Bending, source commit fe20d90a3bdc99e0e2e3745b5f08c0580272c0e9, demos/weak_field_light_bending/Solution.lean, line 143. Physical context: C. M. Will, The Confrontation between General Relativity and Experiment, Living Reviews in Relativity 17, 4 (2014), section on the deflection of light, https://doi.org/10.12942/lrr-2014-4.

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem AtlasLightBending.half_model_comparison :
  ∀ m b : ℝ, 0 < m → 0 < b →
    (∀ ξ : ℝ → Pt 4, FirstOrderRay m 0 b ξ → Tendsto (deflD ξ) atTop (𝓝 (2 * m / b))) ∧
    ¬ LinearVacuum m 0 ∧
    (∃ ξ : ℝ → Pt 4, FirstOrderRay m 0 b ξ) ∧
    (∀ γ : ℝ, ∀ ξ : ℝ → Pt 4, FirstOrderRay m γ b ξ → LinearVacuum m γ →
      ¬ Tendsto (deflD ξ) atTop (𝓝 (2 * m / b))) := by sorry
