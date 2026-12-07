-- Prove2me | Theorems.hex_56.hex_87.Thm_Kyprianou_Ch10_Grey_branching_ode_inverse_branch
-- name    : Kyprianou.Ch10.Grey.branching_ode_inverse_branch
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T00:39:16.193358+00:00
-- url     : https://prove2.me/theorems/5687ab6b-dd03-5a5f-a85e-7263fd567ffe
-- title:
--   Inverse-function assembly of the cumulant ODE on a nonvanishing branch
-- statement:
--   Step B4a of the keystone cumulant-ODE build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution: the inverse-function assembly of the ODE solution on one nonvanishing branch. Let f(q) = psi_T(q) and Phi(w) = int_theta^w dq / f(q) be the time map anchored at theta, on an interval (a, b) with 0 <= a < theta < b on which f never vanishes. If Phi is surjective onto the negative half-line (for every t >= 0 there is w in (a, b) with Phi(w) = -t -- the content step B4b discharges from B3's endpoint divergences), then the inverse branch v(t) = Phi^{-1}(-t) satisfies v(0) = theta, stays in (a, b), and solves the ODE v'(t) = -f(v(t)) at every t >= 0 in HasDerivWithinAt form within Ici 0 (including t = 0). The derivative is proved from the slope of Phi: for s != t, (v s - v t)/(s - t) = -(slope Phi (v t) (v s))^{-1}, and slope Phi (v t) tends to 1/f(v t) as v s -> v t, using continuity of the inverse branch from strict monotonicity. CORRECTION (falsify-first): the finite-time-arrival sub-case feared in the decomposition is vacuous on genuine branches -- the only finite endpoint value of Phi is Phi(0+) when f < 0 near 0, and there u moves away from 0, so -t never meets a finite endpoint value (verified numerically at 40/25 dps in the Feller, pure-drift, CP+killing, pure-killing and heavy-jump countermodel mechanisms: Phi(u(t)) + t = 0 to <= 1e-25, ODE residuals <= 1e-17; the countermodel's Phi(1 -> 0+) is finite, about 0.79, but psi < 0 there so u increases away from 0; the theta = 0 corner -- killing > 0 leaves 0 immediately, killing = 0 has the constant 0 solution -- is handled by the assembly step B4b, not here).
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.1 cumulant ODE; step B4a (inverse-function assembly on a nonvanishing branch) of the keystone-ode build for Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution (4544ec68), following the decomposition in workspace/ch10-branching/cluster-a/DECOMPOSITION.md, falsify-checked numerically at 40/25 dps.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Grey.branching_ode_inverse_branch (T : Mechanism.Parameters) :
    ∀ (a θ b : ℝ), 0 ≤ a → a < θ → θ < b →
      (∀ q ∈ Ioo a b, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
      (∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ioo a b,
        (∫ q in θ..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t) →
      ∃ v : ℝ → ℝ, v 0 = θ ∧ (∀ t, 0 ≤ t → v t ∈ Ioo a b) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
          (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  sorry
