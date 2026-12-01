-- Prove2me | Theorems.hex_8a.hex_ae.Thm_BOLDSelect_Balance_rateI_differentiableAt
-- name    : BOLDSelect.Balance.rateI_differentiableAt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:30:14.113526+00:00
-- url     : https://prove2.me/theorems/8aaed4fa-435b-5a06-a53b-5316d09fc124
-- title:
--   The rate function $u\mapsto I_x(u;\theta)$ is differentiable wherever it is finite nearby
-- statement:
--   Let $F$ be a probability law on $\mathbb R$ (the member $F_x(\theta)$ of a distributional family), with log-moment generating function $\Psi(\gamma)=\log\mathbb E\,e^{\gamma W}\in(-\infty,+\infty]$, $W\sim F$, and rate function
--
--   $$I(u)=\sup_{\gamma\in\mathbb R}\big(\gamma u-\Psi(\gamma)\big).$$
--
--   If $I$ is finite on a neighbourhood of a point $u_0$, then $I$ is differentiable at $u_0$:
--
--   $$D(u_0)=\frac{dI}{du}(u_0)\ \text{exists}.$$
--
--   No assumption on the law is needed beyond its being a probability measure. In particular, the moment generating function may be finite only on a half-line or a bounded interval, and it need not be differentiable on the boundary of its domain.
--
--   The paper works throughout with the derivative $D_x(u;\theta)=\partial I_x(u;\theta)/\partial u$ (§3, p. 3371). Equation (10), $N^n_xD^n_x(u)+N^n_yD^n_y(u)=0$, is solved at plug-in parameters $\theta^n_x$ that need not lie in the intervals $H_x$ where Assumption 2 guarantees continuity of $D_x$. This lemma shows that $D_x(\cdot;\theta)$ is a genuine derivative wherever $I_x(\cdot;\theta)$ is finite nearby, for every parameter $\theta$. With convexity of $I_x(\cdot;\theta)$, it gives a solution of (10) between any two sample means by Darboux's intermediate value theorem for derivatives.
--
--   **Formalization Note** The hypothesis is that `rateI Fam x v θ ≠ ⊤` for all $v$ in a neighbourhood of $u_0$; the conclusion is about the real part of `rateI`, whose derivative is `rateD`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3371 (D_x(u;mu) = d/du I_x(u;mu), equations (9)-(10)); standard convex-duality fact, cf. Dembo and Zeitouni, Large Deviations Techniques and Applications, 2nd ed., Lemma 2.2.5 and Exercise 2.2.24

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

/-- The Legendre transform `I_x(·;θ)` of the log-MGF of a probability law is differentiable at
every point `u` near which it is finite. -/
theorem rateI_differentiableAt {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) (hfin : ∀ᶠ v in 𝓝 u, rateI Fam x v θ ≠ ⊤) :
    DifferentiableAt ℝ (fun v => (rateI Fam x v θ).toReal) u := by sorry

end BOLDSelect.Balance
