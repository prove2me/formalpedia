-- Prove2me | Theorems.hex_c0.hex_50.Thm_GMCPBandit_Regret_explore_count_upper
-- name    : GMCPBandit.Regret.explore_count_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:11:13.250828+00:00
-- url     : https://prove2.me/theorems/c050307e-8114-5804-9f8f-a650579c8740
-- title:
--   Upper tail of the number of forced-exploration rounds: $\mathbb P(\#\{s\le T:\mathcal D_s=1\}\ge a)\le e^{2m-a}$
-- statement:
--   Let $(V_s,A_s)_{s\ge1}$ be the exploration coins of the $\epsilon$-decay random sampling method: $V_s\sim{\rm Unif}[0,1]$, independent across rounds, and round $s$ is a forced-exploration round ($\mathcal D_s=1$) when $V_s\le\min\{1,t_0/s\}$, where $t_0\ge0$. Let $T\ge0$ and let $m$ be a real number with
--   $$
--   \sum_{s=1}^T\min\Big\{1,\frac{t_0}s\Big\}\le m .
--   $$
--   Then for every real $a$,
--   $$
--   \mathbb P\Big(\#\{1\le s\le T:\mathcal D_s=1\}\ge a\Big)\le e^{2m-a}.
--   $$
--
--   The left side of the hypothesis is the expected number of forced-exploration rounds up to $T$ (Proposition 2 counts these rounds for one decision at a time). By `explore_mean_lower` and the harmonic bound, it is $O(t_0\log T)$. Hence the number of exploration rounds up to $t$ exceeds any fixed fraction $\varepsilon t$ only with probability $e^{-\varepsilon t+O(\log t)}$. In the analysis of the whole-sample estimator, exploration rounds are among the "bad rounds", in which a covariate of $U_k$ need not be assigned to $k$. This bound controls their number.
--
--   **Formalization Note** The bound is the multiplicative Chernoff bound `indep_unit_sum_tails` for the independent indicators $\mathbf 1\{V_s\le\min\{1,t_0/s\}\}$, whose means are $\min\{1,t_0/s\}$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 13, ε-decay random sampling and Proposition 2; pp. ec1–ec2, proof of Proposition 2 ((EC.1)–(EC.5))

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

open Classical in
/-- **Upper tail of the number of forced-exploration rounds** (the counting step behind (EC.1)–(EC.5) in
the proof of Proposition 2, for all decisions together). If `∑_{s=1}^T min{1, t₀/s} ≤ m`, then the
number of rounds `s ≤ T` with `𝒟_s = 1` is at least `a` with probability at most `e^{2m − a}`. -/
theorem explore_count_upper {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hVA : IsExplorationCoins P V A) (t0 : ℝ) (ht0 : 0 ≤ t0) (T : ℕ) (m : ℝ)
    (hm : ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) ≤ m) (a : ℝ) :
    P.real {ω | a ≤ (((Finset.Icc 1 T).filter (fun s => explore t0 (fun s => V s ω) s)).card : ℝ)} ≤
      Real.exp (2 * m - a) := by sorry

end GMCPBandit.Regret
