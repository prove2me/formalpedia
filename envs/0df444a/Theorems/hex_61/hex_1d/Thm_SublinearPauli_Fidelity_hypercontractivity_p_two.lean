-- Prove2me | Theorems.hex_61.hex_1d.Thm_SublinearPauli_Fidelity_hypercontractivity_p_two
-- name    : SublinearPauli.Fidelity.hypercontractivity_p_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:02.370135+00:00
-- url     : https://prove2.me/theorems/611d6d87-0456-5ac4-9d62-d24222e3f834
-- title:
--   Bonami–Beckner hypercontractivity, case q = 2
-- statement:
--   Let $\iota$ be a finite set of $n=|\iota|$ bits, $1\le p\le2$, and $r$ real with $r^2\le p-1$. The Bonami–Beckner noise operator flips each bit independently with probability $\frac{1-r}2$:
--
--   $$T_rf(u)=\sum_{v\in\{0,1\}^\iota}\Big(\prod_{i\in\iota}k_r(u_i,v_i)\Big)f(v),\qquad k_r(a,b)=\begin{cases}\frac{1+r}2&a=b\\\frac{1-r}2&a\ne b.\end{cases}$$
--
--   For every $f:\{0,1\}^\iota\to\mathbb R$, with unnormalized norms $\|g\|_s=(\sum_u|g(u)|^s)^{1/s}$,
--
--   $$\|T_rf\|_2^2\le 2^{\,n(1-\frac2p)}\,\|f\|_p^2 .$$
--
--   This is Lemma 1 with $q=2$, $\lambda=r\le\sqrt{(p-1)/(q-1)}$, squared: $\|T_rf\|_2\le2^{(\frac12-\frac1p)n}\|f\|_p$. The paper applies it with $p=1+\lambda$ and $r=\sqrt\lambda$ on $2N$ bits.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, Lemma 1 ([O'D21, p.284]) with q = 2 as used on p.11 and p.14

import Mathlib

namespace SublinearPauli.Fidelity

/-- Bonami–Beckner hypercontractivity, case `q = 2` (Lemma 1, p.11, [O'D21, p.284]), with the
unnormalized norms of the source: for a finite set `ι` of bits, `1 ≤ p ≤ 2`, `r² ≤ p − 1` and
`f : {0,1}^ι → ℝ`, the noise operator `T_r` with kernel `∏_i (1 + r(−1)^{u_i + v_i})/2` satisfies
`‖T_r f‖₂² ≤ 2^{|ι|(1 − 2/p)} ‖f‖_p²`. -/
theorem hypercontractivity_p_two {ι : Type} [Fintype ι] [DecidableEq ι] (p r : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hr : r ^ 2 ≤ p - 1) (f : (ι → Fin 2) → ℝ) :
    ∑ u : ι → Fin 2,
        (∑ v : ι → Fin 2, (∏ i, (if u i = v i then (1 + r) / 2 else (1 - r) / 2)) * f v) ^ 2 ≤
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) * (1 - 2 / p)) * (∑ u, |f u| ^ p) ^ (2 / p) := by sorry

end SublinearPauli.Fidelity
