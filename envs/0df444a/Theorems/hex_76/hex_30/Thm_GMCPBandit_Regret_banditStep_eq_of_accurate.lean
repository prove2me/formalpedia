-- Prove2me | Theorems.hex_76.hex_30.Thm_GMCPBandit_Regret_banditStep_eq_of_accurate
-- name    : GMCPBandit.Regret.banditStep_eq_of_accurate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:05:03.735563+00:00
-- url     : https://prove2.me/theorems/76306b19-0051-5e7d-89a6-8564cf617815
-- title:
--   If every random-sample prediction is within $h/4$ at $x_t\in U_k$, the G-MCP-Bandit plays $k$
-- statement:
--   Consider one round $t$ of the G-MCP-Bandit with input parameters $\theta=(t_0,h,\lambda_{1,0},\lambda_{2,0},a)$, any 2sWL selection rule and any tie-breaking rule for $\arg\max$ that returns a maximizer of the scores within a nonempty shortlist. Suppose that:
--
--   1. round $t$ is not a forced-exploration round, i.e. $\mathcal D_t=0$;
--   2. the covariate $x_t$ lies in $U_k=\{x\in\mathcal X:\mu(x^\top\beta_k)>\max_{j\neq k}\mu(x^\top\beta_j)+h\}$ for a decision $k$;
--   3. for every decision $j$, the random-sample estimate $\beta^{\rm random}_j(t-1)$ (2sWL on $\mathcal R_j(t-1)$ with $\lambda_1(t-1)$) satisfies
--   $$
--   \big|\mu\big(x_t^\top\beta^{\rm random}_j(t-1)\big)-\mu\big(x_t^\top\beta_j\big)\big|\le\frac h4 .
--   $$
--
--   Then the first-level shortlist is $\Pi_t=\{k\}$, and the decision played in round $t$ is $\pi_t=k$.
--
--   This is the second part of Lemma EC.10, combined with the first level of the algorithm (p. 14). On $U_k$, the predicted reward of $k$ exceeds that of every other decision by more than $h/2$, so no other decision enters $\Pi_t$. In the analysis of the whole-sample estimator, it shows that a covariate of $U_k$ can fail to be assigned to $k$ only in exploration rounds or in rounds where some random-sample estimate is inaccurate at that covariate. These are the "bad rounds" discounted by `whole_curvature_transfer`.
--
--   **Formalization Note** The hypothesis is stated directly on predicted rewards rather than on $\|\beta^{\rm random}_j-\beta_j\|_1$; the first part of Lemma EC.10 converts the latter into the former. Since $h/4$ bounds an absolute value, the hypotheses force $h\ge0$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec33, Lemma EC.10 (part 2); p. 14, algorithm box (first level, shortlist Π_t with h/2); p. ec5, proof of Proposition 6

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Accurate random-sample estimates select the optimal decision on `U_k`** (Lemma EC.10, part 2, and its use in
the proof of Proposition 6). In a round `t` without forced exploration, if the covariate `x_t` lies in
`U_k` and every random-sample estimate `β^random_j(t−1)` predicts the expected reward at `x_t` within
`h/4`, then the shortlist `Π_t` is `{k}` and the algorithm plays `k`, whatever the whole-sample
estimates and the tie-breaking rule. -/
theorem banditStep_eq_of_accurate {d K : ℕ} (𝒳 : Set (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (sel : WLSelector d) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (t : ℕ) (x : ℕ → Fin d → ℝ) (y v : ℕ → ℝ)
    (u past : ℕ → Fin K) (k : Fin K) (hexp : ¬ explore θ.t0 v t)
    (hU : x t ∈ optRegion 𝒳 ν g β θ.h k)
    (hacc : ∀ j, |meanFn ν g (x t ⬝ᵥ estOn sel (lam1 θ.lam10 d (t - 1)) θ.a
        (randomSet θ.t0 v u j (t - 1)) x y) - meanFn ν g (x t ⬝ᵥ β j)| ≤ θ.h / 4) :
    banditStep ν g sel tb θ t x y v u past = k := by sorry

end GMCPBandit.Regret
