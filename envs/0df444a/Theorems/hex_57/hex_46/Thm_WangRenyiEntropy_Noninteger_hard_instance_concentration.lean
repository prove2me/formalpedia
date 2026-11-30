-- Prove2me | Theorems.hex_57.hex_46.Thm_WangRenyiEntropy_Noninteger_hard_instance_concentration
-- name    : WangRenyiEntropy.Noninteger.hard_instance_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:09:17.041053+00:00
-- url     : https://prove2.me/theorems/57466075-5caa-51e6-af68-02c409a5a4c1
-- title:
--   Condition (1) of Theorem 3.2: concentration of the Rényi entropy of the hard instance
-- statement:
--   Condition (1) of the proof of Theorem 3.2, with an explicit bound.
--
--   Let $\alpha>0$, $\alpha\ne1$, $K\in\mathbb N$, and let $\nu$ be a law on $[0,K^2]$ with $\mathbb E_\nu[X^2]\le2$ and $\mathbb E_\nu[X^{2\alpha}]\le2$; write $\mu=\mathbb E_\nu X$ and $a=\mathbb E_\nu X^\alpha$. Let $s\ge1$, $m+s\le d$, $t>0$, $0<\varepsilon\le1/16$ with $1-mt\mu\ge4/5$. Draw $U_1,\dots,U_m$ iid from $\nu$ and let $p(U)$ be the hard instance (`hardVec`). With
--   $$h=\frac{\log\big(mt^\alpha a+s^{1-\alpha}(1-mt\mu)^\alpha\big)}{1-\alpha},\qquad\theta_\alpha=\frac{\min\{|1-\alpha|,1\}}4,$$
--   we have
--   $$\Pr\big[|H_\alpha(p(U))-h|>\varepsilon\big]\le 24mt^2+\frac{4(5/4)^{2\alpha}}{\theta_\alpha^2}\Big(\frac{mt^{2\alpha}}{s^{2-2\alpha}\varepsilon^2}+\frac{\alpha^24^{\max\{1-\alpha,0\}}mt^2}{\varepsilon^2}\Big).$$
--
--   The first term bounds $\Pr[R_U<1/2]$ by Chebyshev's inequality (Eq. (12)); the second is Markov's inequality applied to $|F_\alpha(p(U))-f|^2$ on $\{R_U\ge1/2\}$ (Eqs. (13)-(14)), using that a relative error $\theta_\alpha\varepsilon$ in the power sum gives entropy error at most $\varepsilon$.
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed pp. 10-11 (Condition (1), Eqs. (11)-(14))

import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator
import Definitions.hex_35.hex_97.Def_WangRenyiEntropy_Noninteger_HardInstance

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WangRenyiEntropy.Noninteger

theorem hard_instance_concentration (α : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) (K : ℕ)
    (ν : BoundedLaw ((K : ℝ) ^ 2)) (hμ2 : moment ν 2 ≤ 2) (hμ2α : moment ν (2 * α) ≤ 2)
    (d m s : ℕ) (hs : 1 ≤ s) (hms : m + s ≤ d) (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε)
    (hε16 : ε ≤ 1 / 16) (hER : 4 / 5 ≤ 1 - m * t * moment ν 1) :
    hardPrior m ν {U | ε < |Real.log (∑ i, Real.rpow (hardVec d m s t U i) α) / (1 - α) -
        hardLevel α m s t (moment ν 1) (moment ν α)|} ≤
      ENNReal.ofReal (concBound α m s t ε) := by sorry

end WangRenyiEntropy.Noninteger
