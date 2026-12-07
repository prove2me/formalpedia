-- Prove2me | Theorems.hex_ac.hex_2e.Thm_Kyprianou_Ch10_Round8_theorem10_1_cumulant_ode_solution_linear
-- name    : Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution_linear
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T18:28:52.248732+00:00
-- url     : https://prove2.me/theorems/ac2efb47-801f-5cc3-8c16-444f6759c72a
-- title:
--   Theorem 10.1 cumulant ODE, linear case: explicit solution when the mechanism is affine (no jumps, no Gaussian part)
-- statement:
--   Linear special case of the cumulant-ODE existence statement of Theorem 10.1. Let $T$ be a branching mechanism with no jump part ($T.\mathrm{jumps} = 0$) and no Gaussian part ($T.\mathrm{gaussianVariance} = 0$), so that the mechanism is affine: $\psi_T(\theta) = -(q + b\theta)$ with $q = T.\mathrm{killing}$ and $b = T.\mathrm{drift}$. Then there exists a cumulant $u$ satisfying $\mathrm{HasCumulantODE}\, u\, T$: namely $u(t,\theta) = \theta e^{bt} + q \int_0^t e^{bs}\,ds$, which obeys $u(0,\theta) = \theta$, $u(t,\theta) \ge 0$ for $t \ge 0$, and $\partial_t u = -\psi_T(u) = b u + q$. This is the $B0$ sanity child of the general ODE existence node: it validates the $\mathrm{HasCumulantODE}$ API surface (including the corpus's pure-killing case $b = 0$, where $u(t,\theta) = \theta + q t$ is `pureKillingCumulant`) before the nonlinear build. It does not prove the general node.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.1 cumulant ODE; step B0 (sanity child) of the keystone-ode build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution (4544ec68): the linear special case, isolated in the WORMHOLE/MDL decomposition (cluster-a/DECOMPOSITION.md).

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution_linear :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      T.jumps = 0 → T.gaussianVariance = 0 →
      ∃ (u : ℝ → ℝ≥0 → ℝ), Kyprianou.Ch10.Mechanism.HasCumulantODE u T := by
  sorry
