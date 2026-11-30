-- Prove2me | Theorems.hex_b2.hex_cb.Thm_KingmanSubadditive_Ulam_greedy_field_lower
-- name    : KingmanSubadditive.Ulam.greedy_field_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:59.751978+00:00
-- url     : https://prove2.me/theorems/b2cb7251-0b82-5e48-9427-afbf97357148
-- title:
--   Greedy path lower bound for the lattice field
-- statement:
--   Let $0\le p\le1$ and $L+B\le W$. Let $K$ be the operator $(Kh)(z)=\sum_{d\in D_B}\rho_p(d)\,h(z+d)$ of the greedy step kernel $\rho_p(d)=p(1-p)^{\operatorname{idx}(d)}$ on the set $D_B$ of relative positions $(i,j)$, $i,j\ge1$, $i+j\le B$. Then for every $K_0$
--   $$\sum_{k=1}^{K_0}\big(K^k\mathbf 1_{[0,L]^2}\big)(0,0)\le E_{W,p}[L(\omega)],$$
--   where $L(\omega)$ is the longest chain of occupied cells of the Bernoulli($p$) field on the $W\times W$ grid.
--
--   Starting from the corner, the greedy path repeatedly moves to the first occupied cell, in scan order (by anti-diagonals), among the positions $z+d$, $d\in D_B$. The cells it inspects at a step are disjoint from the region strictly north-east of the cell it reaches, so its increments are independent with law $\rho_p$, and $(K^k\mathbf 1_{[0,L]^2})(0,0)$ is the probability that it makes $k$ steps inside $[0,L]^2$. The cells it visits form a chain. This is the lattice version of Kingman's greedy path through a Poisson process.
-- source:
--   Kingman, Subadditive ergodic theory, Ann. Probab. 1(6) (1973) 883-899, https://doi.org/10.1214/aop/1176996798, §2.4, proof of Theorem 8, p. 895 (lower bound via a greedy path; discretised here on a Bernoulli lattice field)

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

namespace KingmanSubadditive.Ulam

theorem greedy_field_lower (W B L K0 : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hLB : L + B ≤ W) :
    ∑ k ∈ Finset.Icc 1 K0, (kernelOp (stepSet B) (stepKernel p))^[k] (boxIndicator L) (0, 0) ≤
      fieldExp W p (fun ω => (fieldLIS ω : ℝ)) := by sorry

end KingmanSubadditive.Ulam
