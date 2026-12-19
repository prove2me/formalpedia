-- Prove2me | Theorems.hex_51.hex_b6.Thm_ChoresWMMS_correction_quotient_derivative
-- name    : ChoresWMMS.correction_quotient_derivative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:24:35.540169+00:00
-- url     : https://prove2.me/theorems/51b68309-e7fe-5984-99c2-93e3b0c13a4b
-- title:
--   $(Q(s)/s)'=(J(s)-Q(s))/s^2$ (Theorem 4.8)
-- statement:
--   Derivative of the normalized correction term (proof of Theorem 4.8).
--
--   Let $Q:\mathbb R\to\mathbb R$, $s\neq0$, and $J\in\mathbb R$. If $Q$ is differentiable at $s$ with
--   $$
--   Q'(s)=\frac{J}{s},
--   $$
--   then $s\mapsto Q(s)/s$ is differentiable at $s$ and
--   $$
--   \Big(\frac{Q(s)}{s}\Big)'=\frac{J-Q(s)}{s^2}.
--   $$
--
--   In the proof of Theorem 4.8, $Q(s)=\int_\rho^s J(q)\,\frac{dq}{q}$ satisfies $Q'(s)=J(s)/s$ (almost everywhere), with $J=J(s)$. The identity above shows that the correction integrand $\frac{J(s)-Q(s)}{s^2}$ is the derivative of $Q(s)/s$, so its integral over $[\rho,r]$ telescopes to $Q(r)/r$, which is cancelled by the endpoint term.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Theorem 4.8, p. 9: 'Then Q(ρ) = 0 and Q′(s) = J(s)/s almost everywhere. ... The correction integral is ∫_ρ^r (J(s) − Q(s))/s^2 ds = ∫_ρ^r (Q(s)/s)′ ds = Q(r)/r.'

import Mathlib

namespace ChoresWMMS

theorem correction_quotient_derivative (Q : ℝ → ℝ) (J s : ℝ) (hs : s ≠ 0) (hQ : HasDerivAt Q (J / s) s) :
    HasDerivAt (fun x => Q x / x) ((J - Q s) / s ^ 2) s := by sorry

end ChoresWMMS
