-- Prove2me | Theorems.hex_4f.hex_cc.Thm_GMCPBandit_Regret_whole_sample_oracle_error
-- name    : GMCPBandit.Regret.whole_sample_oracle_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:19:18.960507+00:00
-- url     : https://prove2.me/theorems/4fcca3de-e57e-5bb9-aa58-aec577fae7ce
-- title:
--   Oracle error of 2sWL on a sample that misses only few rounds of $U$: $\|\hat\beta-\beta\|_1\le4\gamma/c$
-- statement:
--   Let $f(r\mid\eta)=-\log g(r\mid\eta)$ be smooth and convex in $\eta$ for $r\in[-R_{\max},R_{\max}]$, with $f''(r\mid\eta)\le\sigma_2$ for $|\eta|\le bx_{\max}$, and let the 2sWL selection rule return minimizers over the feasible set $\{\|\beta\|_1\le b\}$. Let $A$ be a finite set of rounds with covariates $x_s$ ($\|x_s\|_\infty\le x_{\max}$) and responses $y_s\in[-R_{\max},R_{\max}]$, let $U$ be a set of covariates, and let $W\subseteq A$ be nonempty. Suppose:
--
--   1. **few bad rounds:** there is a set $\mathrm{Bad}$ with $|\mathrm{Bad}|\le\varepsilon|A|$ that contains every $s\in A$ with $x_s\in U$ and $s\notin W$;
--   2. **all-rounds curvature on $U$:** for every feasible $\xi$ and every $u$ with $\|u_{\mathcal S^c}\|_1\le3\|u_{\mathcal S}\|_1$,
--   $$\kappa_1\|u_{\mathcal S}\|_1^2\,|A|\le\sum_{s\in A}\mathbf 1\{x_s\in U\}\,f''(y_s\mid x_s^\top\xi)\,(x_s^\top u)^2;$$
--   3. **constants:** $2c=\kappa_1-16\sigma_2x_{\max}^2\varepsilon>0$, $\lambda>0$ and $ca\ge15$;
--   4. **score:** the target $\beta_s$ is feasible and supported in $\mathcal S$, and for every coordinate $i$
--   $$\Big|\frac1{|W|}\sum_{s\in W}f'(y_s\mid x_s^\top\beta_s)\,x_{s,i}\Big|\le\gamma\le\frac\lambda4;$$
--   5. **beta-min:** $|\beta_{s,j}|\ge5\lambda/c+a\lambda$ for $j\in\mathcal S$.
--
--   Then the 2-step weighted Lasso estimate $\hat\beta$ on the sample $W$ with parameters $(\lambda,a)$ satisfies
--   $$
--   \|\hat\beta-\beta_s\|_1\le\frac{4\gamma}c .
--   $$
--
--   This is the deterministic core of Proposition 6. Taking $A$ to be all rounds up to $t$, $W=\mathcal W_k(t)$ the whole sample of an optimal decision $k$, and $U=U_k$, the hypotheses hold with high probability: the curvature by `whole_sample_curvature_event`, the bad-round bound by `explore_count_upper`, `random_accuracy_next` and `arm_eq_of_accurate`, and the score bound by `whole_sample_score_bound`. The conclusion is the $O(\sqrt{\log t/t})$ convergence of the whole-sample estimator. In the paper this convergence is derived through an i.i.d. sub-sample of $\mathcal W_k(t)$, obtained by rejection sampling (Proposition 5). Here no i.i.d. structure of $\mathcal W_k(t)$ is needed: the curvature of the all-rounds Hessian is transferred to $\mathcal W_k(t)$ deterministically.
--
--   **Formalization Note** The proof applies `whole_curvature_transfer` at every feasible $\xi$ with weights $c_s=f''(y_s\mid x_s^\top\xi)\in[0,\sigma_2]$ (convexity and $|x_s^\top\xi|\le x_{\max}\|\xi\|_1\le bx_{\max}$). This gives the curvature $2c$ on $W$, and `estOn_oracle_error` then yields the bound.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 15, Proposition 6 and its proof (p. ec5); Proposition 5; p. ec26, (EC.88)–(EC.90); Lemma EC.4

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Error of the whole-sample estimator on a deterministic good event** (the deterministic core of
Proposition 6). Let `W ⊆ A` be the sample, `Bad` a set of at most `ε|A|` rounds containing every round of
`A` whose covariate lies in `U` but which is not in `W`, and suppose the all-rounds restricted Hessian on
`U` has curvature `κ₁` uniformly on the feasible set and the cone. If `2c = κ₁ − 16σ₂x_max²ε > 0`, `ca ≥ 15`,
the averaged score at `β_s` over `W` is at most `γ ≤ λ/4` entrywise and `|β_{s,j}| ≥ 5λ/c + aλ` on the support,
then the 2sWL estimate on `W` satisfies `‖β̂ − β_s‖₁ ≤ 4γ/c`. -/
theorem whole_sample_oracle_error {d : ℕ} (g : ℝ → ℝ → ℝ) (Rmax b : ℝ) (sel : WLSelector d)
    (hsel : IsWLSelector g Rmax b sel)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ConvexOn ℝ Set.univ (fun η => negLogDens g r η))
    (xmax σ2 : ℝ) (hxmax : 0 ≤ xmax)
    (hσ2 : ∀ r ∈ Set.Icc (-Rmax) Rmax, ∀ η : ℝ, |η| ≤ b * xmax →
      iteratedDeriv 2 (fun η => negLogDens g r η) η ≤ σ2)
    (A W Bad : Finset ℕ) (hWA : W ⊆ A) (hWne : W.Nonempty)
    (x : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (hx : ∀ s ∈ A, ∀ i, |x s i| ≤ xmax)
    (hy : ∀ s ∈ A, y s ∈ Set.Icc (-Rmax) Rmax) (U : Set (Fin d → ℝ))
    (hBad : ∀ s ∈ A, x s ∈ U → s ∉ W → s ∈ Bad) (ε : ℝ) (hBadc : (Bad.card : ℝ) ≤ ε * A.card)
    (S : Finset (Fin d)) (βs : Fin d → ℝ) (hβs : l1 βs ≤ b) (hsupp : ∀ j, j ∉ S → βs j = 0)
    (κ1 : ℝ)
    (hall : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo Sᶜ u) ≤ 3 * l1 (restrictTo S u) →
      κ1 * l1 (restrictTo S u) ^ 2 * A.card ≤
        ∑ s ∈ A, U.indicator (fun _ => (1 : ℝ)) (x s) *
          iteratedDeriv 2 (fun η => negLogDens g (y s) η) (x s ⬝ᵥ ξ) * (x s ⬝ᵥ u) ^ 2)
    (c : ℝ) (hc : 2 * c = κ1 - 16 * σ2 * xmax ^ 2 * ε) (hc0 : 0 < c)
    (lam a : ℝ) (hlam : 0 < lam) (hca : 15 ≤ c * a) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hγ : ∀ i, |(∑ s ∈ W, deriv (fun η => negLogDens g (y s) η) (x s ⬝ᵥ βs) * x s i) / W.card| ≤ γ)
    (hγlam : γ ≤ lam / 4) (hβmin : ∀ j ∈ S, 5 * lam / c + a * lam ≤ |βs j|) :
    l1 (estOn sel lam a W x y - βs) ≤ 4 * γ / c := by sorry

end GMCPBandit.Regret
