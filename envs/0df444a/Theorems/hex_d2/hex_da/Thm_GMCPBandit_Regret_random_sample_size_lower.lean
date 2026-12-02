-- Prove2me | Theorems.hex_d2.hex_da.Thm_GMCPBandit_Regret_random_sample_size_lower
-- name    : GMCPBandit.Regret.random_sample_size_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:49:20.002151+00:00
-- url     : https://prove2.me/theorems/d2da7833-8e9e-561a-9bcb-6817908f5ebc
-- title:
--   Random sample size lower bound: $\mathbb P\big(n_k\ge\tfrac14C_0\log(T+1)\big)\ge1-\tfrac2{T+1}$ for $t_0=2C_0|\mathcal K|$
-- statement:
--   Under the $\varepsilon$-decay random sampling method of §4 with $|\mathcal K|\ge2$ decisions, let $C_0\ge20$, $t_0=2C_0|\mathcal K|$, and let $T$ be an integer with
--   $$T\ge\max\Big\{\frac{(t_0+1)^2}{e^2}-1,\ e\Big\}.$$
--   Let $\mathcal R_k(T)$ be the set of times $s\le T$ with $V_s\le\min\{1,t_0/s\}$ and $A_s=k$, and $n_k=|\mathcal R_k(T)|$ the random sample size of decision $k$. Then
--   $$\mathbb P\Big(n_k\ge\frac{C_0\log(T+1)}4\Big)\ge1-\frac2{T+1}.$$
--
--   This is the sample-size input of Proposition 4. Its time condition is the one of Proposition 4, which is weaker than the strict inequality $T>(t_0+1)^2/e^2$ of Proposition 2. The bound follows from Proposition 2 applied with $C_0/2$ in place of $C_0$, together with the fact that $\mathcal R_k(T)$ can only grow when $t_0$ increases.
--
--   **Formalization Note** The exploration coins are given by `IsExplorationCoins`; $\mathcal R_k(T)$ is `randomSet (2 * C0 * K) V A k T`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 13, Proposition 2 (random sample size), as used in the proof of Proposition 4 (p. 18; Lemma EC.9, p. ec18) under the time condition T ≥ max{(t0+1)²/e² − 1, e}

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Logarithmic lower bound on the random sample size** (a consequence of Proposition 2 in the
form used by Proposition 4). Let `|𝒦| ≥ 2`, `C₀ ≥ 20`, `t₀ = 2C₀|𝒦|` and
`T ≥ max{(t₀+1)²/e² − 1, e}`. Then the random sample size `n_k = |ℛ_k(T)|` of every decision `k`
satisfies `n_k ≥ C₀ log(T+1)/4` with probability at least `1 − 2/(T+1)`. -/
theorem random_sample_size_lower {K : ℕ} (hK : 2 ≤ K) (C0 : ℝ) (hC0 : 20 ≤ C0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (hVA : IsExplorationCoins P V A)
    (T : ℕ) (hT : max ((2 * C0 * K + 1) ^ 2 / Real.exp 1 ^ 2 - 1) (Real.exp 1) ≤ (T : ℝ))
    (k : Fin K) :
    ENNReal.ofReal (1 - 2 / ((T : ℝ) + 1)) ≤
      P {ω | C0 * Real.log ((T : ℝ) + 1) / 4 ≤
        ((randomSet (2 * C0 * K) (fun s => V s ω) (fun s => A s ω) k T).card : ℝ)} := by sorry

end GMCPBandit.Regret
