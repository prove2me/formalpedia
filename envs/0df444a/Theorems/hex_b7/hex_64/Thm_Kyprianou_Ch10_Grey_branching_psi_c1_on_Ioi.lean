-- Prove2me | Theorems.hex_b7.hex_64.Thm_Kyprianou_Ch10_Grey_branching_psi_c1_on_Ioi
-- name    : Kyprianou.Ch10.Grey.branching_psi_c1_on_Ioi
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T17:54:54.982107+00:00
-- url     : https://prove2.me/theorems/b7641199-c7a6-56de-b745-643fade715aa
-- title:
--   The branching mechanism ψ is C¹ on (0, ∞)
-- statement:
--   For every branching mechanism parameter set $T$ (killing, drift, Gaussian variance, and a jump measure $\nu$ satisfying the second-order integrability condition $\int (1 \wedge z^2)\,\nu(dz) < \infty$), the branching function $v \mapsto \psi_T(v)$, given by the Lévy–Khintchine formula $$\psi_T(v) = -q - b v + \tfrac{\sigma^2}{2} v^2 + \int_0^\infty \big(e^{-vz} - 1 + vz\,\mathbf{1}_{z<1}\big)\,\nu(dz),$$ is continuously differentiable on $(0, \infty)$: at every $v > 0$ it has derivative $$\psi_T'(v) = -b + \sigma^2 v + \int_0^\infty \big({-}z e^{-vz} + z\,\mathbf{1}_{z<1}\big)\,\nu(dz),$$ obtained by differentiating under the integral sign, and this derivative is continuous on $(0, \infty)$. The dominating bound is $z(1-e^{-vz}) \le M z^2$ for $z < 1$ and $z e^{-vz} \le (e\delta)^{-1}$ for $z \ge 1$ when $\delta \le v \le M$, both integrable against $\nu$ by the second-order condition. This is the $C^1$ regularity of $\psi$ on $(0,\infty)$ used in the cumulant ODE theory of Chapter 10 of Kyprianou's *Fluctuations of Lévy Processes with Applications*; $\psi$ need not be differentiable at $0$.
-- source:
--   Kyprianou, Fluctuations of Lévy Processes with Applications, Chapter 10 (branching mechanisms, Lévy–Khintchine form); step B1 of the keystone cumulant-ODE build feeding Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.branching_psi_c1_on_Ioi (T : Kyprianou.Ch10.Mechanism.Parameters) :
    (∀ v : ℝ, 0 < v → HasDerivAt (fun x : ℝ => Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal x))
      (-T.drift + (T.gaussianVariance : ℝ) * v +
        ∫ z : ℝ≥0, (-(z : ℝ) * Real.exp (-v * (z : ℝ))
          + (if z < 1 then (z : ℝ) else 0)) ∂ T.jumps) v) ∧
    ContinuousOn (fun v : ℝ => -T.drift + (T.gaussianVariance : ℝ) * v +
        ∫ z : ℝ≥0, (-(z : ℝ) * Real.exp (-v * (z : ℝ))
          + (if z < 1 then (z : ℝ) else 0)) ∂ T.jumps) (Ioi 0) := by sorry
