-- Prove2me | Theorems.hex_5b.hex_2d.Thm_GMCPBandit_Regret_expected_exploration_count
-- name    : GMCPBandit.Regret.expected_exploration_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:08:51.417496+00:00
-- url     : https://prove2.me/theorems/5b2dabbb-6f0f-5092-b346-a38e398df441
-- title:
--   Expected number of exploration rounds: $\sum_{t=1}^T\mathbb P(\mathcal D_t=1)\le t_0(1+\log T)$
-- statement:
--   Under the $\varepsilon$-decay random sampling method of §4 (p. 13), round $t\ge1$ draws a random sample ($\mathcal D_t=1$) if and only if the uniform coin $V_t\sim\mathrm{Unif}[0,1]$ satisfies $V_t\le\min\{1,t_0/t\}$. For every $t_0\ge0$ and every horizon $T$,
--   $$\sum_{t=1}^T\mathbb P(\mathcal D_t=1)=\sum_{t=1}^T\min\Big\{1,\frac{t_0}t\Big\}\le t_0\,(1+\log T).$$
--
--   This bounds the expected number of exploration rounds, each of which costs regret at most $2R_{\max}$. It is the expected-value form of part 1 of the proof of Theorem 1 ((EC.34)–(EC.38)), where the paper bounds $\sum_kn_k$ with high probability through Proposition 2. With $t_0=2C_0|\mathcal K|$ it contributes $4R_{\max}C_0|\mathcal K|(1+\log T)$ to the cumulative regret.
--
--   **Formalization Note** The coins satisfy `IsExplorationCoins`; the event is `explore t0 V t`, and the probability is `P.real`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec5–ec6, proof of Theorem 1, part 1, (EC.34)–(EC.38); ε-decay random sampling, p. 13

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Expected number of ε-decay exploration rounds** (part 1 of the proof of Theorem 1,
(EC.34)–(EC.38), in expectation). With coins `V_t ∼ Unif[0, 1]`, the round `t` explores iff
`V_t ≤ min{1, t₀/t}`; for `t₀ ≥ 0` the expected number of exploration rounds up to `T` is at most
`t₀(1 + log T)`. -/
theorem expected_exploration_count {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hVA : IsExplorationCoins P V A) (t0 : ℝ) (ht0 : 0 ≤ t0) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, P.real {ω | explore t0 (fun s => V s ω) t} ≤ t0 * (1 + Real.log T) := by sorry

end GMCPBandit.Regret
