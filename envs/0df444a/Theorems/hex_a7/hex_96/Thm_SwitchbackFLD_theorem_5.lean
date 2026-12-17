-- Prove2me | Theorems.hex_a7.hex_96.Thm_SwitchbackFLD_theorem_5
-- name    : SwitchbackFLD.theorem_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:22.752144+00:00
-- url     : https://prove2.me/theorems/a796dce9-7744-5261-85a7-7236ee110856
-- title:
--   Theorem 5 — the three-price total-sales plug-in estimator (21)–(22) is asymptotically unbiased
-- statement:
--   **Theorem 5.** Consider the three-price design $S=(p^*,p^*-\epsilon,p^*-2\epsilon)$ with fixed probabilities $q_0,q_1,q_2>0$ summing to $1$, and $p^*>0$. Consider the class of demand-generating processes satisfying Assumptions 1, 2, 3, 4 and 5 with common constants $\Gamma,d_0,\rho,\epsilon_0,H$. Such a process is a possibly time-varying sequence of distributions over the buyers' private type $(v,\gamma)$, together with post-experiment price beliefs. The plug-in estimator (21)–(22) uses only the total sales $C_t$:
--   $$\hat d(p^*)=\frac1\epsilon\Big[(\hat N^{(1)}-\hat N^{(2)})-\frac{q_2}{q_1}\big((\hat N^{(0)}-\hat N^{(1)})-(\hat N^{(1)}-\hat N^{(2)})\big)\Big],$$
--   with the reconstructions $\hat N^{(i)}$ of (20). It is asymptotically unbiased: for every $\eta>0$ there is $\epsilon_1>0$ such that for every $\epsilon\in(0,\epsilon_1)$ and every process in the class, $\mathbb E_\delta[\hat d(p^*)]$ exists for small $\delta$, $\lim_{\delta\to0}\mathbb E_\delta[\hat d(p^*)]$ exists, and it is within $\eta$ of $d(p^*)=D'(p^*)$.
--
--   Differences from the source:
--   - encoding: prices are nonnegative (pp. 10, 13); p* unrestricted → 0 < p*; reason: for p* = 0 no design with ϵ > 0 has nonnegative prices, so the condition only excludes undefined designs; the upper bound p̄ is any constant ≥ p*
--   - encoding: Definition 1 quantifies over the price perturbation bound ϵ̄ = p* − p(2) = 2ϵ (13) → quantifies over the adjacent gap ϵ < ϵ1; reason: ϵ̄ < ϵ1 iff ϵ < ϵ1/2, so the two forms are equivalent after rescaling ϵ1
--   - reading: fixed post-experiment price beliefs, arbitrary (p. 14) → post-experiment beliefs arbitrary and allowed to depend on the design (S, q, δ); reason: Assumption 5 ties beliefs to the design, and the paper's own construction (proof of Theorem 3, p. 34) uses buyers who believe the current two-price randomization continues after the experiment; Lemma 2's bound is uniform in beliefs
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Theorem 5, p. 20

import Mathlib
import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators

namespace SwitchbackFLD

/-- **Theorem 5** (Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with
Forward-Looking Demand, arXiv:2410.14904v2, Theorem 5, p. 20). Suppose Assumptions 1, 2, 3, 4
and 5 are satisfied. For any fixed, possibly time-varying sequence of distributions over the
buyers' private type `(v, γ)` and post-experiment price beliefs satisfying these assumptions,
the estimator in Equation (21) is asymptotically unbiased.

**Formalization Note.** Three-price design `S = (p*, p* − ϵ, p* − 2ϵ)` with fixed
`q = (q0, q1, q2)`, `q_i > 0`, `Σ q_i = 1` (`q0 = 1 − q1 − q2`, p. 18); prices are
nonnegative, so `0 < p*`. The estimator is the total-sales plug-in estimator (21)–(22), i.e. (19) with the reconstructions `N̂^(i)` of (20). Asymptotic unbiasedness is Definition 1
(`AsympUnbiased`), uniform over the class `InClass` of §3.3: the model with value bound `V`,
Assumptions 1–4 with common constants `Γ, d0, ρ, ϵ0, H` (reference measures `ν` vary within the
class), Assumption 5 (built into the buyers' optimal decisions; post-experiment beliefs
arbitrary), footnote 5. `ϵ` is the adjacent gap; Definition 1's perturbation bound is
`ϵ̄ = 2ϵ`, which only rescales `ϵ1`. -/
theorem theorem_5 (V Γ d0 ρ ϵ0 H pstar : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hp : 0 < pstar) :
    AsympUnbiased q (InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar) (estTotal3 pstar q)
      (fun P => demandGradient P pstar) := by sorry

end SwitchbackFLD
