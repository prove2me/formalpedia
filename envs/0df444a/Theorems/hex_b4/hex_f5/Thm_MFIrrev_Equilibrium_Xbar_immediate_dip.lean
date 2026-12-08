-- Prove2me | Theorems.hex_b4.hex_f5.Thm_MFIrrev_Equilibrium_Xbar_immediate_dip
-- name    : MFIrrev.Equilibrium.Xbar_immediate_dip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:17:29.976714+00:00
-- url     : https://prove2.me/theorems/b4f5fe43-eece-5665-bb71-5c338bebfc0e
-- title:
--   The process $\bar X$ immediately dips below its starting value
-- statement:
--   Work in the regime-switching setting of Section 2 with $\delta>0$, $\sigma_1,\sigma_2>0$ and $p_j\in(0,1)$. Let $\bar X^1$ be the process (4.14) started at $1$,
--
--   $$\bar X^1_t=\exp\Big(-\delta t+\tfrac12\int_0^t\sigma^2_{\varepsilon_s}\,ds+\int_0^t\sigma_{\varepsilon_s}\,dB_s\Big),\qquad t\ge0 .$$
--
--   Then, almost surely, $\bar X^1$ dips below its initial value immediately: for every $h>0$ there is $s\in[0,h)$ with
--
--   $$\bar X^1_s<1 .$$
--
--   Equivalently, the continuous martingale $M_t=\int_0^t\sigma_{\varepsilon_s}dB_s$, whose quadratic variation grows at least like $\min_j\sigma_j^2\,t$, takes values below the drift $\delta t-\frac12\int_0^t\sigma^2_{\varepsilon_s}ds=O(t)$ at arbitrarily small times. This is the regularity of the boundary point for the hitting time $\tau^\star=\inf\{t\ge0:\ \bar X_t\le a_{\varepsilon_t}\}$ of Proposition 4.2(iii). Started from slightly above the free boundary, the process reaches the stopping region after a vanishing time, and this is the probabilistic input of the smooth-fit property of the value function at $a_j$.
--
--   **Formalization Note** The statement holds $P$-almost surely, for all $h>0$ simultaneously. Since $\bar X^1_0=1$, the time $s$ produced is necessarily positive.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, process (4.14), p. 15, and Proposition 4.2(ii)–(iii); used in the smooth-fit argument (cf. Ferrari–Rodosthenous 2020, SIAM J. Control Optim. 58(2), proof of Theorem 4.3(ii): the optimal stopping time from x tends to 0 as x approaches the boundary); regularity of boundary points via the law of the iterated logarithm (Karatzas–Shreve, Brownian Motion and Stochastic Calculus, Thm 2.9.23)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_immediate_dip (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) :
    ∀ᵐ ω ∂P, ∀ h : ℝ≥0, 0 < h → ∃ s : ℝ≥0, s < h ∧ Xbar m S 1 s ω < 1 := by sorry
end MFIrrev.Equilibrium
