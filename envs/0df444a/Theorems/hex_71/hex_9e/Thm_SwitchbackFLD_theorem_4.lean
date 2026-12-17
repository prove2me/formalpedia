-- Prove2me | Theorems.hex_71.hex_9e.Thm_SwitchbackFLD_theorem_4
-- name    : SwitchbackFLD.theorem_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:03.087198+00:00
-- url     : https://prove2.me/theorems/719eaeb1-0bf4-5231-8106-27ba0eea6366
-- title:
--   Theorem 4 — the three-price same-day estimator (19) is asymptotically unbiased
-- statement:
--   **Theorem 4.** Consider the three-price design $S=(p^*,p^*-\epsilon,p^*-2\epsilon)$ with fixed probabilities $q_0,q_1,q_2>0$ summing to $1$, and $p^*>0$. Consider the class of demand-generating processes satisfying Assumptions 1, 2, 3, 4 and 5 with common constants $\Gamma,d_0,\rho,\epsilon_0,H$. Such a process is a possibly time-varying sequence of distributions over the buyers' private type $(v,\gamma)$, together with post-experiment price beliefs. The estimator (19),
--   $$\hat d(p^*)=\frac1\epsilon\Big[(N^{(1)}-N^{(2)})-\frac{q_2}{q_1}\big((N^{(0)}-N^{(1)})-(N^{(1)}-N^{(2)})\big)\Big],$$
--   is asymptotically unbiased over this class (Definition 1).
--
--   Differences from the source:
--   - encoding: prices are nonnegative (pp. 10, 13); p* unrestricted → 0 < p*; reason: for p* = 0 no design with ϵ > 0 has nonnegative prices, so the condition only excludes undefined designs; the upper bound p̄ is any constant ≥ p*
--   - encoding: Definition 1 quantifies over the price perturbation bound ϵ̄ = p* − p(2) = 2ϵ (13) → quantifies over the adjacent gap ϵ < ϵ1; reason: ϵ̄ < ϵ1 iff ϵ < ϵ1/2, so the two forms are equivalent after rescaling ϵ1
--   - reading: fixed post-experiment price beliefs, arbitrary (p. 14) → post-experiment beliefs arbitrary and allowed to depend on the design (S, q, δ); reason: Assumption 5 ties beliefs to the design, and the paper's own construction (proof of Theorem 3, p. 34) uses buyers who believe the current two-price randomization continues after the experiment; Lemma 2's bound is uniform in beliefs
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Theorem 4, p. 19 (proof pp. 40–41)

import Mathlib
import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators

namespace SwitchbackFLD

/-- **Theorem 4** (Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with
Forward-Looking Demand, arXiv:2410.14904v2, Theorem 4, p. 19). Suppose Assumptions 1, 2, 3, 4
and 5 are satisfied. For any fixed, possibly time-varying sequence of distributions over the
buyers' private type `(v, γ)` and post-experiment price beliefs satisfying these assumptions,
the estimator in Equation (19) is asymptotically unbiased.

**Formalization Note.** Three-price design `S = (p*, p* − ϵ, p* − 2ϵ)` with fixed
`q = (q0, q1, q2)`, `q_i > 0`, `Σ q_i = 1` (`q0 = 1 − q1 − q2`, p. 18); prices are
nonnegative, so `0 < p*`. The estimator is the same-day estimator (19). Asymptotic unbiasedness is Definition 1
(`AsympUnbiased`), uniform over the class `InClass` of §3.3: the model with value bound `V`,
Assumptions 1–4 with common constants `Γ, d0, ρ, ϵ0, H` (reference measures `ν` vary within the
class), Assumption 5 (built into the buyers' optimal decisions; post-experiment beliefs
arbitrary), footnote 5. `ϵ` is the adjacent gap; Definition 1's perturbation bound is
`ϵ̄ = 2ϵ`, which only rescales `ϵ1`. -/
theorem theorem_4 (V Γ d0 ρ ϵ0 H pstar : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hp : 0 < pstar) :
    AsympUnbiased q (InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar) (estSameDay3 pstar q)
      (fun P => demandGradient P pstar) := by sorry

end SwitchbackFLD
