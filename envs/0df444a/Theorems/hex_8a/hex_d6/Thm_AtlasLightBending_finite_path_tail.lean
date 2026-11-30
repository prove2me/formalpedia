-- Prove2me | Theorems.hex_8a.hex_d6.Thm_AtlasLightBending_finite_path_tail
-- name    : AtlasLightBending.finite_path_tail
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-29T17:14:46.38074+00:00
-- url     : https://prove2.me/theorems/8ad66a10-5c8d-4086-8e0a-158882902276
-- title:
--   A finite-path error bound for first-order light bending
-- statement:
--   Let $b>0$, let $\xi$ be a first-order null ray of the static model with parameters $m,\gamma$, and let $L>0$ be the half-path length. The finite transverse velocity difference obeys
--   $$
--   \left|\frac{2(1+\gamma)m}{b}-D_\xi(L)\right|\leq\frac{|(1+\gamma)m|b}{L^2}.
--   $$
--   For $m>0$ in linearized vacuum this becomes $|4m/b-D_\xi(L)|\leq 2mb/L^2$. The estimate controls the effect of using finite endpoints in the first-order calculation.
-- source:
--   ATLAS Light Bending, source commit fe20d90a3bdc99e0e2e3745b5f08c0580272c0e9, demos/weak_field_light_bending/Solution.lean, line 154. Physical context: C. M. Will, The Confrontation between General Relativity and Experiment, Living Reviews in Relativity 17, 4 (2014), section on the deflection of light, https://doi.org/10.12942/lrr-2014-4.

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem AtlasLightBending.finite_path_tail :
  ∀ m γ b : ℝ, 0 < b → ∀ ξ : ℝ → Pt 4, FirstOrderRay m γ b ξ →
    (∀ L : ℝ, 0 < L → |2 * ((1 + γ) * m) / b - deflD ξ L| ≤ |(1 + γ) * m| * b / L ^ 2) ∧
    (0 < m → LinearVacuum m γ → ∀ L : ℝ, 0 < L → |4 * m / b - deflD ξ L| ≤ 2 * m * b / L ^ 2) := by sorry
