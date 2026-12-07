-- Prove2me | Theorems.hex_97.hex_b6.Thm_AdessoEoF_eq_S53
-- name    : AdessoEoF.eq_S53
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:37.19148+00:00
-- url     : https://prove2.me/theorems/97b6a892-08fc-53c4-ad76-52f5fd1de77b
-- title:
--   Eq. (S53) — thermal log-Sobolev supporting-line inequality
-- statement:
--   Let $z_n\ge0$ with $\sum_nz_n^2=1$ and let $0<q<t\le1$. With $F_t(z)=\sum_n(n+1)(tz_n-z_{n+1})^2$ and $H(z^2)=-\sum_nz_n^2\ln z_n^2$,
--
--   $$
--   H(z^2)+\lambda_{q,t}F_t(z)\;\ge\;\mathcal E(q)+\lambda_{q,t}\frac{(t-q)^2}{1-q^2}.
--   $$
--
--   This is a global supporting-line inequality for the thermal entropy–energy curve and closes the proof of Theorem 1.
--
--   Differences from the source:
--   - encoding: the inequality in $\mathbb R$ → the same inequality in $[0,\infty]$; reason: every term is nonnegative ($\lambda_{q,t}>0$); when $H$ or $F_t$ diverges the source inequality is trivially true
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 9, Eq. (S53)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars

open scoped ENNReal

namespace AdessoEoF

/-- **Thermal log-Sobolev closure, Eq. (S53).** arXiv:2608.01909v3, p. 9. For every nonnegative
sequence `z` with `∑ₙ zₙ² = 1` and all `0 < q < t ≤ 1`,
`H(z²) + λ_{q,t} F_t(z) ≥ ℰ(q) + λ_{q,t} (t − q)²/(1 − q²)`, where
`F_t(z) = ∑ₙ (n+1)(t zₙ − z_{n+1})²`. Stated in `[0, ∞]` (both sides are sums of nonnegative
terms; `λ_{q,t} > 0`). -/
theorem eq_S53 (z : ℕ → ℝ) (hz0 : ∀ n, 0 ≤ z n) (hz : HasSum (fun n => z n ^ 2) 1)
    (q t : ℝ) (hq : 0 < q) (hqt : q < t) (ht : t ≤ 1) :
    ENNReal.ofReal (calE q + lam q t * ((t - q) ^ 2 / (1 - q ^ 2))) ≤
      seqEntropy (fun n => z n ^ 2) + ENNReal.ofReal (lam q t) * dirichletF t z := by sorry

end AdessoEoF
