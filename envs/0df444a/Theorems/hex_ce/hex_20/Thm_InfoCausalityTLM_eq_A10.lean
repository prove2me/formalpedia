-- Prove2me | Theorems.hex_ce.hex_20.Thm_InfoCausalityTLM_eq_A10
-- name    : InfoCausalityTLM.eq_A10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:32.197126+00:00
-- url     : https://prove2.me/theorems/ce20f1d9-a5c3-5ea2-b60b-19f7ae899606
-- title:
--   Eq. (A10) (corrected: ξ > 0) — $\lim_{e\to0}\partial_e^2\,(\xi+e\eta)\log(\xi+e\eta)=\eta^2/\xi$
-- statement:
--   For every $\xi>0$ and every real $\eta$,
--
--   $$
--   \lim_{e_c\to0}\frac{\partial^2}{\partial e_c^2}\,(\xi+e_c\eta)\log(\xi+e_c\eta)=\frac{\eta^2}{\xi},
--   $$
--
--   with the natural logarithm. This is the formula used to take the vanishing-capacity limit of each entropy term of the information causality inequality.
--
--   Differences from the source:
--   - correction: for $\xi,\eta\in\mathbb R$ → for $\xi>0$, $\eta\in\mathbb R$; reason: at $\xi=0$ the right side $\eta^2/0$ is undefined and for $\eta\ne0$ the second derivative $\eta^2/(e_c\eta)$ is unbounded as $e_c\to0$ (counterexample $\xi=0,\eta=1$), and for $\xi<0$ the logarithm is of a negative number; every use in Appendix A has $\xi$ a positive probability ($P(b\mid y)/2$ or $1/2$)
--   - reading: $\log$ → natural logarithm; reason: the printed identity holds exactly for the natural logarithm (base $b$ gives $\eta^2/(\xi\ln b)$); the constant factor is common to all terms of (2) and cancels
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Eq. (A10), p. 6

import Mathlib

namespace InfoCausalityTLM

/-- Gachechiladze and Miklin, arXiv:2609.10508v1, Eq. (A10), p. 6:
`lim_{e_c → 0} ∂²/∂e_c² (ξ + e_c η) log(ξ + e_c η) = η²/ξ`, for `ξ > 0`, `η ∈ ℝ`
(natural logarithm). -/
theorem eq_A10 (ξ η : ℝ) (hξ : 0 < ξ) :
    Filter.Tendsto
      (fun e : ℝ => deriv (deriv (fun t : ℝ => (ξ + t * η) * Real.log (ξ + t * η))) e)
      (nhds 0) (nhds (η ^ 2 / ξ)) := by sorry

end InfoCausalityTLM
