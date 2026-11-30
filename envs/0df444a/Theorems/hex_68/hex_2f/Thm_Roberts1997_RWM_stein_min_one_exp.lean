-- Prove2me | Theorems.hex_68.hex_2f.Thm_Roberts1997_RWM_stein_min_one_exp
-- name    : Roberts1997.RWM.stein_min_one_exp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:14:29.174151+00:00
-- url     : https://prove2.me/theorems/682f1daf-a144-54ba-a948-6b033deb8f1f
-- title:
--   Stein identity for $1\wedge e^y$: $\mathbb E[Zg(sZ+w)]=s\,\mathbb E[g'(sZ+w)]$
-- statement:
--   Let $g(y)=1\wedge e^{y}$ and let $g'(y)=e^{y}\mathbf 1\{y<0\}$ be its almost-everywhere derivative. For a standard normal random variable $Z\sim N(0,1)$ and all real $s,w$,
--
--   $$
--   \mathbb E\bigl[Z\,g(sZ+w)\bigr]=s\,\mathbb E\bigl[g'(sZ+w)\bigr].
--   $$
--
--   This is Stein's identity (Gaussian integration by parts) for the Lipschitz but non-smooth function $g$. In the proof of the diffusion limit of the random walk Metropolis algorithm it computes the drift of the first coordinate: with $s=\sigma_n(\log f)'(x_1)$ and $w$ the contribution of the other coordinates to the log acceptance ratio, it turns $n\,\mathbb E[\sigma_n\xi_1\,(1\wedge\pi_n(Y)/\pi_n(x))]$ into $n\sigma_n^2(\log f)'(x_1)\,\mathbb E[g'(\cdot)]$, whose limit is $\tfrac12 h(l)(\log f)'(x_1)$.
--
--   **Formalization Note** `gmin` and `gder` are the functions $g$ and $g'$ of the definition file `Roberts1997_RWM_Characteristics`; $g'(0)=0$.
-- source:
--   Roberts, Gelman, Gilks (1997), Ann. Appl. Probab. 7(1), https://doi.org/10.1214/aoap/1034625254, proof of Lemma 2.6 (pp. 116-118), drift term n E[(V(Y_1)-V(x_1)) M(log f(Y_1)/f(x_1))]

import Definitions.hex_9c.hex_ca.Def_Roberts1997_RWM_Characteristics

open MeasureTheory ProbabilityTheory

namespace Roberts1997.RWM

/-- Gaussian integration by parts for `g(y) = 1 ∧ e^y`. -/
theorem stein_min_one_exp (s w : ℝ) :
    ∫ z, z * gmin (s * z + w) ∂(gaussianReal 0 1) =
      s * ∫ z, gder (s * z + w) ∂(gaussianReal 0 1) := by sorry

end Roberts1997.RWM
