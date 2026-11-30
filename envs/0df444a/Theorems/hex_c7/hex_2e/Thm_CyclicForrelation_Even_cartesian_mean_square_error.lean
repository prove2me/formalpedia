-- Prove2me | Theorems.hex_c7.hex_2e.Thm_CyclicForrelation_Even_cartesian_mean_square_error
-- name    : CyclicForrelation.Even.cartesian_mean_square_error
-- status  : Open
-- author  : @Yuxin
-- created : 2026-11-27T22:00:49.466422+00:00
-- url     : https://prove2.me/theorems/c72ee80a-eac4-5612-af42-c7910c859b04
-- title:
--   Theorem 10 proof, Eqs. (29)–(31) — mean-square error of estimator (28) is $\le\varepsilon^2/4$ when $q=\lceil16N^{1-2/k}\varepsilon^{-4/k}\rceil<N$
-- statement:
--   Let $k\ge4$ be even, $0<\varepsilon<1$, $N=2^n$, and $q=\lceil16N^{1-2/k}\varepsilon^{-4/k}\rceil$. Assume $q<N$. For every oracle tuple $f$, let $X=(X_{j,i})_{j<k,i<q}$ be uniform, and let $\widetilde T_k(f,X)$ be the Cartesian estimator of Eq. (28). Then
--   $$\mathbb E_X\big[(\widetilde T_k(f,X)-T_k(f))^2\big]\ \le\ \frac{\varepsilon^2}{4}.$$
--
--   This is the variance analysis in the proof of Theorem 10. The estimator is unbiased, $\mathbb E\,\widetilde T_k=N^{k/2-1}\mathbb E\,h=T_k$. Decomposing pairs of index tuples by their overlap $S$ gives
--   $$\operatorname{Var}\widetilde T_k\le N^{k-2}\sum_{\emptyset\ne S}\|h_S\|_2^2\,q^{-|S|}.$$
--   Claim 11 and $q<N$ bound each term by $M=N^{k/2-1}/q^{k/2}$ (for independent $S$, using $|S|\le k/2$) or by $M^2$ (otherwise). The choice of $q$ gives $M\le\varepsilon^2/4^k$, hence $\operatorname{Var}\le2^k(M+M^2)<\varepsilon^2/4$.
--
--   **Formalization Note** The expectation over the uniform array is written as a sum over the finite type `SampleArray n k q` divided by its cardinality, multiplied out.
-- source:
--   Zhang–Shao, Exponential Quantum–Classical Query Separations for Cyclic Forrelation (STOC 2027 submission 333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf; arXiv:2610.41694), Section 3, proof of Theorem 10, Eqs. (28)–(31) and Claim 11, pp. 16–18 (case q < N).

import Definitions.hex_8f.hex_4b.Def_CyclicForrelation_Even_sampling
import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity

namespace CyclicForrelation.Even

/-- Eqs. (29)–(31): with q = ⌈16 N^(1-2/k) ε^(-4/k)⌉ < N, the Cartesian estimator (28) is
unbiased with variance below ε²/4, so its mean-square error over uniform sample arrays is
at most ε²/4. -/
theorem cartesian_mean_square_error (n k : ℕ) (hk : 4 ≤ k) (heven : Even k) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hq : ⌈16 * samplingScale n k ε⌉₊ < cubeSize n)
    (f : OracleTuple n k) :
    ∑ X : SampleArray n k ⌈16 * samplingScale n k ε⌉₊,
        (cartesianEstimator f X - cyclicTrace f) ^ 2 ≤
      ε ^ 2 / 4 * (Fintype.card (SampleArray n k ⌈16 * samplingScale n k ε⌉₊) : ℝ) := by sorry

end CyclicForrelation.Even
