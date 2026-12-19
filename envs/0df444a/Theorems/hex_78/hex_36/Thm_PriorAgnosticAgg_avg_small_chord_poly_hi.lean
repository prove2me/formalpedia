-- Prove2me | Theorems.hex_78.hex_36.Thm_PriorAgnosticAgg_avg_small_chord_poly_hi
-- name    : PriorAgnosticAgg.avg_small_chord_poly_hi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:43:25.441058+00:00
-- url     : https://prove2.me/theorems/7836d9e3-7259-5272-b80a-dc4a8bc64651
-- title:
--   Simple averaging, small-prior chord polynomial on $\lambda\in[1/10,1/5]$
-- statement:
--   **Chord condition for the small-prior certificate (polynomial form), $\lambda\in[\tfrac1{10},\tfrac15]$.** Let $\alpha=\frac{11+17\lambda}{500\lambda}$ and $\gamma=\frac{39+198\lambda-1300\lambda^2}{2000\lambda^2}$, let $s=\lambda(1-\lambda)$ and $v=\lambda^2+w(1-2\lambda)$. The displayed polynomial $Q(\lambda,w)$ equals
--   $$Q=2000\lambda\Bigl[s(s+v)\bigl(\tfrac1{16}+2\alpha(v+s)+\gamma v\bigr)-\bigl((v+s)(v-s)-(1-2\lambda)v\bigr)^2\Bigr].$$
--   The theorem states that $Q(\lambda,w)\ge0$ for all $\lambda\in[\tfrac1{10},\tfrac15]$ and $w\in[0,1]$.
--
--   This is condition 3 of the simple-averaging certificate (chord $x+y=2(xy+s)$) for priors $\lambda\le\tfrac15$. Together with the other half of the $\lambda$-range it feeds [the small-prior certificate](p2m:theorem/4daa8389-91b4-5f80-9c5b-692b025c120c).
-- source:
--   arXiv:2604.24517v2, Table 2 and Table 4 (Simple Averaging, worst-case regret 0.0625); proof of Theorem 3.2 (binary-signal regret L(f | Θ, π))

import Mathlib

namespace PriorAgnosticAgg
theorem avg_small_chord_poly_hi (l w : ℝ) (h1 : 1/10 ≤ l) (h2 : l ≤ 1/5) (h3 : 0 ≤ w) (h4 : w ≤ 1) :
    0 ≤ (-32000*l^7*w^2 + 64000*l^7*w - 32000*l^7 + 64000*l^6*w^3 - 96000*l^6*w^2 - 2600*l^6*w + 33300*l^6 - 32000*l^5*w^4 - 32000*l^5*w^3 + 156656*l^5*w^2 - 77760*l^5*w - 9634*l^5 + 64000*l^4*w^4 - 80000*l^4*w^3 - 42456*l^4*w^2 + 50266*l^4*w + 82*l^4 - 48000*l^3*w^4 + 88000*l^3*w^3 - 24048*l^3*w^2 - 10366*l^3*w + 252*l^3 + 16000*l^2*w^4 - 32000*l^2*w^3 + 13718*l^2*w^2 + 421*l^2*w - 2000*l*w^4 + 4000*l*w^3 - 1909*l*w^2 + 39*l*w + 39*w^2) := by sorry
end PriorAgnosticAgg
