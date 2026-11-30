-- Prove2me | Theorems.hex_63.hex_fd.Thm_KingmanSubadditive_Ulam_kernelOp_iterate_box_ge
-- name    : KingmanSubadditive.Ulam.kernelOp_iterate_box_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:58.574149+00:00
-- url     : https://prove2.me/theorems/63fd2488-38b3-5d49-85b2-b22d167861aa
-- title:
--   Chebyshev lower bound for a walk with a positive kernel to stay in a box
-- statement:
--   Let $\rho\ge0$ be a kernel on a finite set $D\subset\mathbb N^2$ with mass $s=\sum_{d}\rho(d)>0$ and moments $m_1=\sum\rho(d)d_1$, $m_2=\sum\rho(d)d_1^2$, $n_1=\sum\rho(d)d_2$, $n_2=\sum\rho(d)d_2^2$. If $k m_1<sL$ and $k n_1<sL$, then
--   $$\big(K^k\mathbf 1_{[0,L]^2}\big)(0,0)\ \ge\ s^k\Big(1-\frac{k\,m_2/s}{(L-k m_1/s)^2}-\frac{k\,n_2/s}{(L-k n_1/s)^2}\Big),\qquad (Kh)(z)=\sum_{d\in D}\rho(d)h(z+d).$$
--
--   Normalising, $s^{-k}K^k\mathbf 1_{[0,L]^2}(0,0)$ is the probability that a sum of $k$ independent steps with law $\rho/s$ stays in $[0,L]^2$; the bound is Chebyshev's inequality for each coordinate (the variance of a step being at most its second moment). It is the law of large numbers for the greedy path in quantitative form.
-- source:
--   Kingman, Subadditive ergodic theory, Ann. Probab. 1(6) (1973) 883-899, https://doi.org/10.1214/aop/1176996798, §2.4, proof of Theorem 8, p. 895 (lower bound via a greedy path; discretised here on a Bernoulli lattice field)

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

namespace KingmanSubadditive.Ulam

theorem kernelOp_iterate_box_ge (D : Finset (ℕ × ℕ)) (ρ : ℕ × ℕ → ℝ)
    (hρ : ∀ d ∈ D, 0 ≤ ρ d) (L k : ℕ) (s m1 m2 n1 n2 : ℝ)
    (hs : ∑ d ∈ D, ρ d = s) (hm1 : ∑ d ∈ D, ρ d * (d.1 : ℝ) = m1)
    (hm2 : ∑ d ∈ D, ρ d * (d.1 : ℝ) ^ 2 = m2) (hn1 : ∑ d ∈ D, ρ d * (d.2 : ℝ) = n1)
    (hn2 : ∑ d ∈ D, ρ d * (d.2 : ℝ) ^ 2 = n2) (hs0 : 0 < s)
    (hx : (k : ℝ) * m1 < s * L) (hy : (k : ℝ) * n1 < s * L) :
    s ^ k * (1 - (k : ℝ) * (m2 / s) / ((L : ℝ) - k * m1 / s) ^ 2
        - (k : ℝ) * (n2 / s) / ((L : ℝ) - k * n1 / s) ^ 2) ≤
      (kernelOp D ρ)^[k] (boxIndicator L) (0, 0) := by sorry

end KingmanSubadditive.Ulam
