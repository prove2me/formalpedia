-- Prove2me | Theorems.hex_a1.hex_55.Thm_KingmanSubadditive_Ulam_greedy_kernel_sum_lower
-- name    : KingmanSubadditive.Ulam.greedy_kernel_sum_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:08:45.366863+00:00
-- url     : https://prove2.me/theorems/a1556ec6-de33-5f71-8288-7a3c2b6624d6
-- title:
--   The greedy path makes about $(8/\pi)^{1/2}\sqrt N$ steps
-- statement:
--   For every $\eta>0$ there is $N_0$ such that for all $N\ge N_0$ there is $W_0$ such that for all $W\ge W_0$ one can choose $B,L,K_0$ with $L+B\le W$ and
--   $$(1-\eta)\Big(\frac8\pi\Big)^{1/2}\sqrt N\ \le\ \sum_{k=1}^{K_0}\big(K^k\mathbf 1_{[0,L]^2}\big)(0,0),$$
--   where $K$ is the operator $(Kh)(z)=\sum_{d\in D_B}\rho_p(d)h(z+d)$ of the greedy step kernel with $p=N/W^2$.
--
--   With $p=N/W^2$ the field has $N$ occupied cells on average. Each greedy step advances each coordinate by about $(\pi/(8p))^{1/2}$ on average, so the path makes about $W(8p/\pi)^{1/2}=(8/\pi)^{1/2}\sqrt N$ steps before leaving the grid; this is Kingman's estimate $c\ge(8/\pi)^{1/2}$ in lattice form.
-- source:
--   Kingman, Subadditive ergodic theory, Ann. Probab. 1(6) (1973) 883-899, https://doi.org/10.1214/aop/1176996798, §2.4, proof of Theorem 8, p. 895 (lower bound via a greedy path; discretised here on a Bernoulli lattice field)

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

namespace KingmanSubadditive.Ulam

theorem greedy_kernel_sum_lower (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ W0 : ℕ, ∀ W : ℕ, W0 ≤ W →
      ∃ B L K0 : ℕ, L + B ≤ W ∧
        (1 - η) * Real.sqrt (8 / Real.pi) * Real.sqrt N ≤
          ∑ k ∈ Finset.Icc 1 K0,
            (kernelOp (stepSet B) (stepKernel ((N : ℝ) / (W : ℝ) ^ 2)))^[k] (boxIndicator L) (0, 0) := by sorry

end KingmanSubadditive.Ulam
