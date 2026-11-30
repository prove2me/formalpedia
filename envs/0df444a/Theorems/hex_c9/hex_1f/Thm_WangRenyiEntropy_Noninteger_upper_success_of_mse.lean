-- Prove2me | Theorems.hex_c9.hex_1f.Thm_WangRenyiEntropy_Noninteger_upper_success_of_mse
-- name    : WangRenyiEntropy.Noninteger.upper_success_of_mse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:44:57.882979+00:00
-- url     : https://prove2.me/theorems/c91f0e62-eddc-48f6-ac93-5867c0c3fec0
-- title:
--   Markov step of Theorem 4.1 with arbitrary failure probability $\delta$
-- statement:
--   The concluding step of the proof of Theorem 4.1, with an arbitrary failure probability.
--
--   Fix a noninteger order $\alpha>0$, a constant $c$ as in Lemma 2.2, an alphabet size $d\ge1$, and a best degree-$K$ approximation $Q_K$ of $x^\alpha$ on $[0,1]$ ($K$ the degree of Eq. (20)). Let $0<\varepsilon\le 1$, $n>0$, $\delta>0$, write $L=\log(ed)$ and $C_\alpha$ for the constant of Lemma 4.2, and suppose
--   $$C_\alpha^4\Big(\frac{d^{\max\{2,2\alpha\}}}{(nL)^{2\alpha}}+\mathbf 1_{\alpha>1/2}\frac{d^{|1-1/\alpha|}}{n}\Big)\le\frac{\delta\,\min\{1,|1-\alpha|^2\}\,\varepsilon^2}{4}.$$
--   Then for every law $p$ on $d$ symbols, when $X_i,Y_i\sim\mathrm{Poi}(np_i)$ are independent, the estimator $\widehat H$ of Eq. (20) satisfies
--   $$\Pr\big[|\widehat H-H_\alpha(p)|\le\varepsilon\big]\ge 1-\delta.$$
--
--   By Lemma 4.3 the left side of the hypothesis bounds the relative mean square error of the power-sum estimate; Markov's inequality, the clipping to $I_\alpha$ and $|\log(1+x)|\le2|x|$ for $|x|\le1/2$ then give the claim. With $\delta=1/3$ this is Theorem 4.1; a smaller $\delta$ leaves room for the multinomial simulation.
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed p. 17 (proof of Theorem 4.1)

import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WangRenyiEntropy.Noninteger

theorem upper_success_of_mse (α c : ℝ) (hα : NonintegerOrder α)
    (hc : ApproximationConstant α c) (d : ℕ) (hd : 1 ≤ d)
    (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (n δ : ℝ) (hn : 0 < n) (hδ : 0 < δ)
    (hsmall : (estimatorConstant α c) ^ 4 *
      (Real.rpow d (max 2 (2 * α)) / Real.rpow (n * logScale d) (2 * α) +
        if 1 / 2 < α then Real.rpow d |1 - 1 / α| / n else 0) ≤
        δ * min 1 (|1 - α| ^ 2) * ε ^ 2 / 4) :
    ∀ p : Law d, ENNReal.ofReal (1 - δ) ≤ (twoBatchLaw n p)
        {xy | |entropyEstimate α n d Q xy - entropy α p| ≤ ε} := by sorry

end WangRenyiEntropy.Noninteger
