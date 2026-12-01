-- Prove2me | Theorems.hex_7e.hex_b3.Thm_SmoothAmbEq_Gaussian_ito_integral_affine
-- name    : SmoothAmbEq.Gaussian.ito_integral_affine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:25:27.041182+00:00
-- url     : https://prove2.me/theorems/7eb372ff-2362-5412-9831-4606c1d2da1f
-- title:
--   Itô integral of an integrand affine in Brownian motion
-- statement:
--   Let $W$ be a standard Brownian motion on a probability space $(\Omega,\mathcal F,P)$, fix $t_0\ge 0$, and let $B_v=W_{t_0+v}-W_{t_0}$, $v\ge0$, be the Brownian increments after $t_0$, with natural filtration $(\mathcal F^B_v)_{v\ge 0}$. Let $\tau\ge 0$ and let $p,q:\mathbb R\to\mathbb R$ be continuously differentiable with derivatives $p',q'$. Consider the integrand
--
--   $$H_v=\mathbf 1_{\{v\le\tau\}}\bigl(p(v)+q(v)\,B_v\bigr),\qquad v\ge 0,$$
--
--   (any process $H$ that agrees with this for all $v$ on almost every path, and whose square is locally integrable in time on every path, is allowed). Then $H$ has an Itô integral against $B$ in the step-approximation sense of Ethier and Kurtz, and for every $v\ge0$, writing $s=v\wedge\tau$,
--
--   $$\int_0^v H_u\,dB_u = p(s)B_s+\tfrac12 q(s)B_s^2-\int_0^s p'(u)B_u\,du-\tfrac12\int_0^s q'(u)B_u^2\,du-\tfrac12\int_0^s q(u)\,du .$$
--
--   This is Itô's formula for $f(u,x)=p(u)x+\tfrac12 q(u)x^2$, stopped at $\tau$. It gives the explicit stochastic integral of the diffusion term of the wealth equation (5.2) under the candidate strategy $\pi^*$ of (5.12), whose integrand is affine in the posterior mean $\beta^z$ and hence in the Brownian increments, and is the existence half of condition (i) of Definition 5.1 for $\pi^*$.
--
--   **Formalization Note** The Itô integral is `EthierKurtz.HasBrownianItoIntegral` with respect to the shifted Brownian motion `shiftBM W t₀` and its natural filtration; time is elapsed time in $\mathbb R_{\ge0}$ and the integrand is read at `u.toNNReal`.
-- source:
--   Karatzas and Shreve, Brownian Motion and Stochastic Calculus (2nd ed., 1991), Section 3.3.A, Theorem 3.3.6 (Itô's rule) applied to f(u,x) = p(u)x + q(u)x^2/2; stochastic integral as in Ethier and Kurtz, Markov Processes (1986), Ch. 5, Sec. 2; used for Guan, Liang, Xia, arXiv:2302.08181v1, Definition 5.1(i), p. 15, wealth equation (5.2) under (5.12), Appendix G, p. 39

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Itô integral of an integrand that is affine in the shifted Brownian motion and cut off at
`τ`: for `C¹` coefficients `p`, `q`, the process `1_{v ≤ τ}(p(v) + q(v) B_v)`, `B = W_{t₀+·} - W_{t₀}`,
has the Itô integral given by Itô's formula for `f(u, x) = p(u) x + ½ q(u) x²`, stopped at `τ`. -/
theorem ito_integral_affine {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (t₀ τ : ℝ)
    (hτ : 0 ≤ τ) (p p' q q' : ℝ → ℝ) (hp : ∀ u, HasDerivAt p (p' u) u)
    (hq : ∀ u, HasDerivAt q (q' u) u) (hp' : Continuous p') (hq' : Continuous q')
    (H : ℝ≥0 → Ω → ℝ)
    (hH1 : ∀ (t : ℝ≥0) ω, IntervalIntegrable (fun u : ℝ => H u.toNNReal ω ^ 2) volume 0 t.val)
    (hH : ∀ᵐ ω ∂P, ∀ w : ℝ≥0,
      H w ω = if (w : ℝ) ≤ τ then p w + q w * shiftBM W t₀ w ω else 0) :
    EthierKurtz.HasBrownianItoIntegral P (shiftFiltration W t₀) (shiftBM W t₀) H
      (fun v ω =>
        (p (min (v : ℝ) τ) * shiftBM W t₀ (min (v : ℝ) τ).toNNReal ω +
            1 / 2 * q (min (v : ℝ) τ) * shiftBM W t₀ (min (v : ℝ) τ).toNNReal ω ^ 2)
          - ((∫ u in (0 : ℝ)..min (v : ℝ) τ, p' u * shiftBM W t₀ u.toNNReal ω) +
              1 / 2 * ∫ u in (0 : ℝ)..min (v : ℝ) τ, q' u * shiftBM W t₀ u.toNNReal ω ^ 2)
          - 1 / 2 * ∫ u in (0 : ℝ)..min (v : ℝ) τ, q u) := by sorry

end SmoothAmbEq.Gaussian
