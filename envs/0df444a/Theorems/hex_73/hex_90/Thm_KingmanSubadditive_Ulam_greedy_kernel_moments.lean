-- Prove2me | Theorems.hex_73.hex_90.Thm_KingmanSubadditive_Ulam_greedy_kernel_moments
-- name    : KingmanSubadditive.Ulam.greedy_kernel_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:00.616134+00:00
-- url     : https://prove2.me/theorems/739092b7-4bb1-5f00-ba72-e98231d13f8a
-- title:
--   Mass and moments of the greedy step kernel
-- statement:
--   Let $0<p\le1$ and $\rho_p(d)=p(1-p)^{\operatorname{idx}(d)}$ for $d=(i,j)\in D_B$ (relative positions with $i,j\ge1$, $i+j\le B$, scanned by anti-diagonals, $\operatorname{idx}(i,j)=\frac{(i+j-1)(i+j-2)}2+i-1$). Then
--
--   1. $\sum_{d\in D_B}\rho_p(d)=1-(1-p)^{B(B-1)/2}$;
--   2. $\sum_{d}\rho_p(d)\,i\le 1+\sqrt{\pi/(8p)}$;
--   3. $\sum_{d}\rho_p(d)\,j\le 7+\sqrt{\pi/(8p)}$;
--   4. $\sum_{d}\rho_p(d)\,i^2\le 4/p+8$ and $\sum_d\rho_p(d)\,j^2\le4/p+8$.
--
--   These are the lattice counterparts of the facts that, in a unit-rate Poisson process, the first point of the quadrant hit by the line $x+y=t$ has $P(x+y>t)=e^{-t^2/2}$ and mean coordinate $\int_0^\infty\!\int_0^\infty x e^{-\frac12(x+y)^2}\,dx\,dy=(\pi/8)^{1/2}$ (Kingman, p. 895): each coordinate of a greedy step has mean at most $(\pi/(8p))^{1/2}+O(1)$.
-- source:
--   Kingman, Subadditive ergodic theory, Ann. Probab. 1(6) (1973) 883-899, https://doi.org/10.1214/aop/1176996798, §2.4, proof of Theorem 8, p. 895 (lower bound via a greedy path; discretised here on a Bernoulli lattice field)

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField

namespace KingmanSubadditive.Ulam

theorem greedy_kernel_moments (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (B : ℕ) :
    ∑ d ∈ stepSet B, stepKernel p d = 1 - (1 - p) ^ (B * (B - 1) / 2) ∧
    ∑ d ∈ stepSet B, stepKernel p d * (d.1 : ℝ) ≤ 1 + Real.sqrt (Real.pi / (8 * p)) ∧
    ∑ d ∈ stepSet B, stepKernel p d * (d.2 : ℝ) ≤ 7 + Real.sqrt (Real.pi / (8 * p)) ∧
    ∑ d ∈ stepSet B, stepKernel p d * (d.1 : ℝ) ^ 2 ≤ 4 / p + 8 ∧
    ∑ d ∈ stepSet B, stepKernel p d * (d.2 : ℝ) ^ 2 ≤ 4 / p + 8 := by sorry

end KingmanSubadditive.Ulam
