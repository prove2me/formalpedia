-- Prove2me | Theorems.hex_b9.hex_8c.Thm_GMCPBandit_Regret_whole_estimate_on_good_path
-- name    : GMCPBandit.Regret.whole_estimate_on_good_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:29:30.746748+00:00
-- url     : https://prove2.me/theorems/b98cd8f4-00c3-5a98-93c3-3b6d6af2f269
-- title:
--   Error of the whole-sample estimator $\beta^{\rm whole}_k(t)$ on a good sample path: $\|\beta^{\rm whole}_k(t)-\beta_k\|_1\le16\tau/(cpt)$
-- statement:
--   Assume A.1 and A.5, and consider the G-MCP-Bandit run on a sample path $\omega$ with input parameters $\theta=(t_0,h,\lambda_{1,0},\lambda_{2,0},a)$, any 2sWL selection rule and any tie-breaking rule that returns a maximizer within a nonempty shortlist. Fix a decision $k$ with support $\mathcal S_k$, a horizon $t\ge1$, $\lambda=\lambda_2(t)>0$, and constants $\kappa_1,\varepsilon,p>0,\tau\ge0,c>0$. Suppose that on this path:
--
--   1. **curvature on $U_k$:** for every feasible $\xi$ and every $u$ with $\|u_{\mathcal S_k^c}\|_1\le3\|u_{\mathcal S_k}\|_1$,
--   $$\kappa_1\|u_{\mathcal S_k}\|_1^2\,t\le\sum_{s=1}^t\mathbf 1\{X_s\in U_k\}f''(R_s(k)\mid X_s^\top\xi)(X_s^\top u)^2;$$
--   2. **few exploration rounds:** at most $\varepsilon t/2$ rounds $s\le t$ have $\mathcal D_s=1$;
--   3. **few inaccurate rounds:** at most $\varepsilon t/2$ rounds $s\le t$ have $|\mu(X_s^\top\beta^{\rm random}_j(s-1))-\mu(X_s^\top\beta_j)|>h/4$ for some $j$;
--   4. **many covariates in $U_k$:** more than $pt/2$ rounds $s\le t$ have $X_s\in U_k$, and $\varepsilon\le p/4$;
--   5. **score:** for every coordinate $i$,
--   $$\Big|\sum_{s\in\mathcal W_k(t)}f'(R_s(k)\mid X_s^\top\beta_k)X_{s,i}\Big|\le\tau\le\frac{\lambda\,pt}{16};$$
--   6. **constants:** $2c=\kappa_1-16\sigma_2x_{\max}^2\varepsilon$, $ca\ge15$ and $5\lambda/c+a\lambda\le\beta_{\min}$.
--
--   Then
--   $$
--   \big\|\beta^{\rm whole}_k(t)-\beta_k\big\|_1\le\frac{16\,\tau}{c\,p\,t}.
--   $$
--
--   This is the pathwise form of Proposition 6, the convergence of the whole-sample estimator of an optimal decision. Each hypothesis holds with high probability: 1 by `whole_sample_curvature_event`, 2 by `explore_count_upper`, 3 by `inaccurate_round_count`, 4 by `covariate_count_lower` (with $p=p^*$), and 5 by `whole_sample_score_bound`, which makes $\tau$ of order $\sqrt t$, so the error is of order $1/\sqrt t$.
--
--   **Formalization Note** By `arm_eq_of_accurate`, every round of $U_k$ outside exploration and inaccurate rounds belongs to the whole sample $\mathcal W_k(t)$. Hence at most $\varepsilon t$ rounds of $U_k$ are missing from $\mathcal W_k(t)$, and $|\mathcal W_k(t)|\ge pt/2-\varepsilon t\ge pt/4$. The bound then follows from `whole_sample_oracle_error` with $\gamma=\tau/|\mathcal W_k(t)|\le\lambda/4$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 15, Propositions 5 and 6, proofs pp. ec4–ec5; p. ec33, Lemma EC.10; p. 14, algorithm box

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

open Classical in
/-- **Convergence of the whole-sample estimator on a good sample path** (Proposition 6, pathwise). On a
sample path where the all-rounds restricted Hessian on `U_k` has curvature `κ₁`, at most `εt/2` rounds
are forced explorations, at most `εt/2` rounds have a first-level prediction off by more than `h/4`,
more than `pt/2` covariates fall in `U_k` (`ε ≤ p/4`), and the whole-sample score at `β_k` is at most
`τ ≤ λ₂(t) pt/16` entrywise, the whole-sample estimator satisfies
`‖β^whole_k(t) − β_k‖₁ ≤ 16τ/(cpt)`, where `2c = κ₁ − 16σ₂x_max²ε > 0`, `ca ≥ 15` and β-min holds. -/
theorem whole_estimate_on_good_path {Ω : Type*} {d K : ℕ} [NeZero K] (𝒳 : Set (Fin d → ℝ))
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b σ σ2 σ3 : ℝ)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (hdom : ∀ s, 1 ≤ s → X s ω ∈ 𝒳) (hrew : ∀ s, 1 ≤ s → ∀ k, |R s ω k| ≤ Rmax)
    (k : Fin K) (t : ℕ) (ht : 1 ≤ t) (κ1 ε p τ c : ℝ)
    (hcurv : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo (supp (β k))ᶜ u) ≤ 3 * l1 (restrictTo (supp (β k)) u) →
      κ1 * l1 (restrictTo (supp (β k)) u) ^ 2 * t ≤
        ∑ s ∈ Finset.Icc 1 t, (optRegion 𝒳 ν g β θ.h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
          iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) * (X s ω ⬝ᵥ u) ^ 2)
    (hexp : (((Finset.Icc 1 t).filter (fun s => explore θ.t0 (fun s => V s ω) s)).card : ℝ) ≤
      ε * t / 2)
    (hacc : (((Finset.Icc 1 t).filter (fun s => ∃ j : Fin K, θ.h / 4 <
      |meanFn ν g (X s ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j (s - 1) ω) -
        meanFn ν g (X s ω ⬝ᵥ β j)|)).card : ℝ) ≤ ε * t / 2)
    (hU : p * t / 2 < (((Finset.Icc 1 t).filter
      (fun s => X s ω ∈ optRegion 𝒳 ν g β θ.h k)).card : ℝ))
    (hp : 0 < p) (hεp : ε ≤ p / 4)
    (hscore : ∀ i, |∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k t,
      deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i| ≤ τ)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ lam2 θ.lam20 d t * (p * t / 4) / 4)
    (hc : 2 * c = κ1 - 16 * σ2 * xmax ^ 2 * ε) (hc0 : 0 < c) (hlam : 0 < lam2 θ.lam20 d t)
    (hca : 15 ≤ c * θ.a)
    (hβmin : 5 * lam2 θ.lam20 d t / c + θ.a * lam2 θ.lam20 d t ≤ βmin) :
    l1 (betaWhole ν g sel tb θ X R V A k t ω - β k) ≤ 16 * τ / (c * p * t) := by sorry

end GMCPBandit.Regret
