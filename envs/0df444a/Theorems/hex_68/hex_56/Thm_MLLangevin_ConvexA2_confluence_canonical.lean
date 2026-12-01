-- Prove2me | Theorems.hex_68.hex_56.Thm_MLLangevin_ConvexA2_confluence_canonical
-- name    : MLLangevin.ConvexA2.confluence_canonical
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:37:21.617232+00:00
-- url     : https://prove2.me/theorems/6856f76a-7a05-5bc9-98a9-b8ccb4f59af0
-- title:
--   Discrete confluence: $\mathbb E|\bar Y^{h}_n-\bar X^{h/2}_{2n}|^2 \le C h^2$
-- statement:
--   Discrete confluence estimate (hypothesis $(\mathbf H_2)$ with $\mathfrak a = 2$) for the Euler scheme of $dX_t = b(X_t)\,dt + \sigma\,dW_t$, on the canonical noise space.
--
--   Let $b:\mathbb R^d\to\mathbb R^d$ be $L$-Lipschitz, strongly monotone with constant $\alpha$, i.e. $\langle b(y)-b(x),\,y-x\rangle\le -\alpha|x-y|^2$, with $0<\alpha\le L$, and of class $\mathcal C^2$ with bounded first and second derivatives. Let $0<h\le \alpha/L^2$. Let $(\zeta_k)_{k\ge0}$ be i.i.d. $\mathcal N(0,\tfrac h2 I_d)$ (fine Brownian increments over steps of length $h/2$), let $(\bar X_k)$ be the Euler scheme with step $h/2$ driven by $\zeta$, and let $(\bar Y_n)$ be the Euler scheme with step $h$ driven by the coarse increments $\zeta_{2n}+\zeta_{2n+1}$, both started at $x$:
--   $$\bar X_{k+1} = \bar X_k + \tfrac h2\, b(\bar X_k) + \sigma\zeta_k,\qquad \bar Y_{n+1} = \bar Y_n + h\, b(\bar Y_n) + \sigma(\zeta_{2n}+\zeta_{2n+1}).$$
--   Then for every reference point $x_\star\in\mathbb R^d$ and every $n\ge0$,
--   $$\mathbb E\,|\bar Y_n - \bar X_{2n}|^2 \le \frac{2h^2}{\alpha}\Bigl[\Bigl(\frac{L^2}{4\alpha}+\frac{hL^2}{16}\Bigr)\Bigl(2|b(x_\star)|^2 + 2L^2\Bigl(|x-x_\star|^2 + |b(x_\star)|^2\bigl(\tfrac1{L^2}+\tfrac2{\alpha^2}\bigr) + \tfrac{2\sigma^2 d}{\alpha}\Bigr)\Bigr) + \frac{\sigma^4\|\Delta b\|^2_{2,\infty}}{16\alpha} + \frac{L^2\sigma^2 d}{8}\Bigr].$$
--
--   In particular $\|\bar X^{h,x}_{nh} - \bar X^{h/2,x}_{nh}\|_2 \le c_2\, h$ uniformly in $n$, which is $(\mathbf H_2)$ with $\mathfrak a = 2$ (Proposition 5.1 (ii) of the source); here the constant is obtained by a purely discrete argument comparing one coarse step with two fine steps, using a Gaussian heat bound for the $\Delta b$ term.
--
--   **Formalization Note** The fine noise law is `noiseLaw d (h/2)` $=\mathcal N(0,\tfrac h2 I_d)^{\otimes\mathbb N}$, the schemes are `eulerSeq`, and $\|\Delta b\|^2_{2,\infty}$ is `lapNormSq b`. The expectation is written as a lower Lebesgue integral of `ENNReal.ofReal` of the squared norm.
-- source:
--   Egéa–Panloup, Multilevel-Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, Proposition 5.1 (ii), p. 33 (hypothesis (H2) with 𝔞 = 2, p. 7)

import Mathlib
import Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
import Definitions.hex_cb.hex_39.Def_MLLangevin_ConvexA2_DriftNorms

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open EthierKurtz

namespace MLLangevin.ConvexA2

theorem confluence_canonical {d : ℕ} {b : SDEState d → SDEState d} {L α σ h : ℝ}
    (hLip : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖) (hC : MLLangevin.ConvexA1.CondC b α)
    (hα : 0 < α) (hαL : α ≤ L) (hb2 : C2Bounded b) (hh : 0 < h) (hhα : h ≤ α / L ^ 2)
    (x xs : SDEState d) (n : ℕ) :
    ∫⁻ z, ENNReal.ofReal (‖eulerSeq b σ h x (fun k => z (2 * k) + z (2 * k + 1)) n
        - eulerSeq b σ (h / 2) x z (2 * n)‖ ^ 2) ∂noiseLaw d (h / 2)
      ≤ ENNReal.ofReal (2 * h ^ 2 / α * ((L ^ 2 / (4 * α) + h * L ^ 2 / 16) * (2 * ‖b xs‖ ^ 2
          + 2 * L ^ 2 * (‖x - xs‖ ^ 2 + (‖b xs‖ ^ 2 * (1 / L ^ 2 + 2 / α ^ 2) + 2 * σ ^ 2 * d / α)))
          + (σ ^ 4 * lapNormSq b / (16 * α) + L ^ 2 * σ ^ 2 * d / 8))) := by sorry

end MLLangevin.ConvexA2
