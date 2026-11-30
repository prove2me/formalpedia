-- Prove2me | Theorems.hex_b3.hex_6e.Thm_CyclicForrelation_Even_single_run_sampling_estimate
-- name    : CyclicForrelation.Even.single_run_sampling_estimate
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-11-27T16:23:01.307497+00:00
-- url     : https://prove2.me/theorems/b36e8645-26d0-43b8-853f-0f384d0387d8
-- title:
--   Theorem 10 proof, p. 18 — single run of estimator (28) with $q=\lceil 16N^{1-2/k}\varepsilon^{-4/k}\rceil<N$ succeeds w.p. $\ge 3/4$
-- statement:
--   Let $k\ge4$ be even, $0<\varepsilon<1$, $N=2^n$, and put
--   $$q=\left\lceil 16\,N^{1-2/k}\varepsilon^{-4/k}\right\rceil .$$
--   Assume $q<N$ (the non-exhaustive branch on p. 18). For each oracle $f_j$ draw $q$ independent uniform points $X_{j,1},\dots,X_{j,q}\in\mathbb F_2^n$, query $f_j$ there (all $kq$ locations fixed in advance, repetitions charged), and output the Cartesian estimator of Eq. (28),
--   $$\widetilde T_k=\frac{N^{k/2-1}}{q^k}\sum_{i_1,\dots,i_k=1}^{q}h(X_{1,i_1},\dots,X_{k,i_k}),\qquad h(x)=\prod_{j}f_j(x_j)\,(-1)^{\sum_j x_j\cdot x_{j+1}},\ x_{k+1}=x_1 .$$
--   Then for **every** tuple of sign functions $f_1,\dots,f_k$,
--   $$\Pr\big[\,|\widetilde T_k-T_k(f)|\le\varepsilon\,\big]\ \ge\ \tfrac34 ,$$
--   where $T_k(f)=N^{-1}\operatorname{Tr}(D_{f_1}H^{\otimes n}\cdots D_{f_k}H^{\otimes n})$ is the normalized cyclic trace, and the success event is measurable.
--
--   This is the single-run guarantee inside the proof of Theorem 10: $\widetilde T_k$ is unbiased, the $U$-statistic variance decomposition and Claim 11 give $\operatorname{Var}(\widetilde T_k)\le 2^k(M+M^2)$ with $M=N^{k/2-1}/q^{k/2}\le\varepsilon^2/4^k$ (using $q<N$ and that independent sets of the even $k$-cycle have size $\le k/2$), hence $\operatorname{Var}(\widetilde T_k)<\varepsilon^2/4$, and Chebyshev's inequality finishes. The exhaustive branch $q\ge N$ is excluded by hypothesis; it is handled separately by querying all $kN$ values.
-- source:
--   Zhang–Shao, Exponential Quantum–Classical Query Separations for Cyclic Forrelation (STOC 2027 submission 333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf; arXiv:2610.41694), Section 3, proof of Theorem 10, pp. 16–18: estimator Eq. (28), Claim 11, choice q = ⌈16N^{1−2/k}ε^{−4/k}⌉ and the Chebyshev bound Pr[|T̃_k − T_k| > ε] ≤ 1/4 on p. 18 (case q < N).

import Definitions.hex_8f.hex_4b.Def_CyclicForrelation_Even_sampling
import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity

namespace CyclicForrelation.Even

/-- p. 18 of the proof of Theorem 10: with q = ⌈16 N^(1-2/k) ε^(-4/k)⌉ < N, one run of the
Cartesian estimator (28) is ε-accurate with probability at least 3/4 on every input. -/
theorem single_run_sampling_estimate (n k : ℕ) (hk : 4 ≤ k) (heven : Even k) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hq : ⌈16 * samplingScale n k ε⌉₊ < cubeSize n) :
    Estimates (samplingAlgorithm n k ⌈16 * samplingScale n k ε⌉₊) (traceTarget n k) ε (3 / 4) := by sorry

end CyclicForrelation.Even
