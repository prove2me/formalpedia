-- Prove2me | Theorems.hex_52.hex_5d.Thm_SwitchbackFLD_appendix_E
-- name    : SwitchbackFLD.appendix_E
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:06.12599+00:00
-- url     : https://prove2.me/theorems/525d1aa1-6a9a-570c-a851-9f3cb5392f0e
-- title:
--   Appendix E — with stochastic demand shocks, both three-price estimators have conditional bias ≤ Kϵ a.s. and unconditional iterated limit E[d_ζ(p*)]
-- statement:
--   **Appendix E (stochastic demand-generating process, pp. 43–45).** Fix the three-price design $S=(p^*,p^*-\epsilon,p^*-2\epsilon)$ with $q_0,q_1,q_2>0$, $\sum q_i=1$, $p^*>0$, and class constants $V,\Gamma,d_0,\rho,\epsilon_0,H$. There are constants $K>0$ and $\bar\epsilon>0$ such that the following holds for every probability space $(Z,\mu_Z)$ of demand shocks and every assignment $\zeta\mapsto P_\zeta$ of a realised buyer population such that, for $\mu_Z$-almost every $\zeta$, $P_\zeta$ satisfies the model and Assumptions 1–5 with these (deterministic) constants, and for either estimator $\hat d$ — the same-day estimator (19) or the total-sales estimator (21):
--   1. (conditional) for almost every $\zeta$ and every $\epsilon\in(0,\bar\epsilon)$ (one probability-one event for all $\epsilon$), $\mathbb E_{\epsilon,\delta}[\hat d(p^*)\mid\zeta]$ exists for small $\delta$, its limit as $\delta\to0$ exists, and $\big|\lim_{\delta\to0}\mathbb E_{\epsilon,\delta}[\hat d(p^*)\mid\zeta]-d_\zeta(p^*)\big|\le K\epsilon$;
--   2. (unconditional) if $\zeta\mapsto\mathbb E_{\epsilon,\delta}[\hat d(p^*)\mid\zeta]$ and $\zeta\mapsto d_\zeta(p^*)$ are measurable, then $\lim_{\epsilon\to0}\lim_{\delta\to0}\mathbb E_{\epsilon,\delta}[\hat d(p^*)]=\mathbb E[d_\zeta(p^*)]$, where $\mathbb E_{\epsilon,\delta}[\hat d(p^*)]=\int\mathbb E_{\epsilon,\delta}[\hat d(p^*)\mid\zeta]\,\mu_Z(d\zeta)$; both limits exist.
--
--   Differences from the source:
--   - generalization: buyer identities in one fixed space Ω, values and patience v(ω, ζ_t(ω)), γ(ω, ζ_t(ω)) → an arbitrary realised population P_ζ for each shock ζ; reason: the paper's shock model gives, for each ζ, one such population, so it is an instance of the Lean family; the paper's argument is conditional on the realisation and uses only the realised population's regularity
--   - reading: ζ ↦ ν_ζ a measurable kernel, jointly measurable versions of densities and conditional demands (p. 44) → in the unconditional clause, ζ ↦ E[d̂ | ζ] and ζ ↦ d_ζ(p*) are a.e.-measurable; reason: this is what the paper's measurability requirement is used for (dominated convergence over shocks); without it the Lean integral of a non-measurable function is the junk value 0
--   - encoding: the constant K and the admissible ϵ are "the same constants" as in the main argument → ∃ K, ϵ̄ > 0 chosen before the shock model, depending on the class constants and q only; reason: (37)–(38), p. 41, give K and the allowable ϵ uniformly over the class, which is what "with the same constants" asserts
--   - encoding: the price perturbation bound ϵ̄ = 2ϵ and lim_{ϵ→0}, lim_{δ→0} → the adjacent gap ϵ and one-sided limits ϵ → 0+, δ → 0+; reason: rescaling of ϵ only; ϵ > 0 and δ ∈ (0,1) are the meaningful values
--   - reading: "≤ Kϵ a.s." with ϵ fixed in E_{ϵ,δ} → one full-measure event of shocks on which the bound holds for every ϵ < ϵ̄; reason: the paper fixes the probability-one event on which the assumptions hold before ϵ (p. 44) and the bound holds for every realization in it; this order implies the per-ϵ reading
--   - reading: fixed post-experiment price beliefs, arbitrary (p. 14) → post-experiment beliefs arbitrary and allowed to depend on the design (S, q, δ); reason: Assumption 5 ties beliefs to the design, and the paper's own construction (proof of Theorem 3, p. 34) uses buyers who believe the current two-price randomization continues after the experiment; Lemma 2's bound is uniform in beliefs
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Appendix E (Applicability to Stochastic Demand-Generating Process), pp. 43–45

import Mathlib
import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators

namespace SwitchbackFLD

open MeasureTheory Filter Topology

/-- **Appendix E** (Applicability to Stochastic Demand-Generating Process) (Wu, Johari, Syrgkanis
and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2,
Appendix E, pp. 43–45). Demand shocks `ζ` are drawn from a probability space; on an event of
probability one the realized sequence of buyer distributions satisfies the main regularity
assumptions with deterministic constants `Γ, H, d0, ρ, ϵ0` common across shock realizations, and
buyer beliefs satisfy Assumption 5. "Conditional on such a shock realization, the arguments for
the three-price estimators apply with the same constants. Consequently, for either estimator,
`|lim_{δ→0} E_{ϵ,δ}[d̂(p*) | ζ] − d_ζ(p*)| ≤ Kϵ` a.s." (p. 44), and "Dominated convergence over
shocks therefore also gives `lim_{ϵ→0} lim_{δ→0} E_{ϵ,δ}[d̂(p*)] = E[d_ζ(p*)]`" (p. 45).

**Formalization Note.**
* The shock space is a probability space `(Z, μZ)`. Conditional on `ζ` the buyer population is
  deterministic, `Pz ζ`; conditional on `ζ` prices are i.i.d. `∼ q` and `T` is an independent
  geometric horizon (p. 44), so `E_{ϵ,δ}[d̂ | ζ]` is `swExp q δ (est (Pz ζ) ϵ δ)`, and the
  unconditional expectation is its `μZ`-integral. The a.s. regularity of the realized sequence
  with deterministic constants (Assumption 6 and the shock version of Assumption 4, p. 44) is
  `∀ᵐ ζ, InClass … (Pz ζ)` (the class of Theorems 4–5 with the same constants; values in
  `[0, V]`, beliefs as in Assumption 5, nonnegative prices). `d_ζ(p*)` is the demand gradient of
  the realized population.
* "Either estimator" is the same-day estimator (19) and the total-sales estimator (21). The
  constants `K` and the admissible range `ϵ < ϵ̄` are those of the main argument ((37)–(38),
  p. 41): they depend on the class constants and `q` only, so they are chosen before the shock
  model.
* The paper requires `ζ ↦ ν_ζ` to be a measurable kernel and jointly measurable versions of the
  densities and conditional demands (p. 44); what the unconditional clause uses of this is that
  the conditional expected estimator and `d_ζ(p*)` are measurable in `ζ`, which is assumed in that
  clause (without it the Bochner integral of a non-measurable function would be the junk `0`).
* The shock model of p. 43 fixes one identity space `Ω` and lets values and patience depend on
  `(ω, ζ_t(ω))`; here the realized population `Pz ζ` is arbitrary, which contains that model.
* `ϵ` is the adjacent gap (the perturbation bound is `2ϵ`); limits are one-sided.
* "a.s." is one probability-one event serving every `ϵ < ϵ̄` (`∀ᵐ ζ, ∀ ϵ`): the paper fixes the
  event on which the assumptions hold before `ϵ` ("On an event of probability one, impose…",
  p. 44) and the bound holds for every realization in it; this implies the per-`ϵ` reading. -/
theorem appendix_E (V Γ d0 ρ ϵ0 H pstar : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hp : 0 < pstar) :
    ∃ Kc ϵbar : ℝ, 0 < Kc ∧ 0 < ϵbar ∧
      ∀ (Z : Type) [MeasurableSpace Z] (μZ : Measure Z) [IsProbabilityMeasure μZ]
        (Pz : Z → Population),
        (∀ᵐ ζ ∂μZ, InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar (Pz ζ)) →
        ∀ est : Population → ℝ → ℝ → ℕ → (ℕ → Fin 3) → ℝ,
          (est = estSameDay3 pstar q ∨ est = estTotal3 pstar q) →
          (∀ᵐ ζ ∂μZ, ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵbar →
            (∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable q δ (est (Pz ζ) ϵ δ)) ∧
            ∃ L : ℝ, Tendsto (fun δ => swExp q δ (est (Pz ζ) ϵ δ)) (𝓝[>] 0) (𝓝 L) ∧
              |L - demandGradient (Pz ζ) pstar| ≤ Kc * ϵ) ∧
          ((∀ ϵ δ : ℝ, AEMeasurable (fun ζ => swExp q δ (est (Pz ζ) ϵ δ)) μZ) →
            AEMeasurable (fun ζ => demandGradient (Pz ζ) pstar) μZ →
            ∃ lim1 : ℝ → ℝ,
              (∀ᶠ ϵ in 𝓝[>] (0 : ℝ),
                Tendsto (fun δ => ∫ ζ, swExp q δ (est (Pz ζ) ϵ δ) ∂μZ) (𝓝[>] 0)
                  (𝓝 (lim1 ϵ))) ∧
              Tendsto lim1 (𝓝[>] 0) (𝓝 (∫ ζ, demandGradient (Pz ζ) pstar ∂μZ))) := by sorry

end SwitchbackFLD
