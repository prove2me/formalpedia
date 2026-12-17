-- Prove2me | Theorems.hex_57.hex_ee.Thm_SwitchbackFLD_lemma_3
-- name    : SwitchbackFLD.lemma_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:59.871144+00:00
-- url     : https://prove2.me/theorems/57ee26ae-8aa6-5590-82f8-266ca19b5957
-- title:
--   Lemma 3 — homogeneous patience: estimator (19) is asymptotically unbiased, with bias at most C·ϵ
-- statement:
--   **Lemma 3.** Assume the setting of Theorem 4: the three-price design with fixed $q_i>0$, $\sum_iq_i=1$, $p^*>0$, and the class of processes satisfying Assumptions 1–5 with common constants $\Gamma,d_0,\rho,\epsilon_0,H$. Restrict to the processes in which every buyer has the same patience level $\gamma$; $\gamma$ may differ between processes. Then:
--   1. the same-day estimator (19) is asymptotically unbiased (Definition 1) over this subclass;
--   2. there are constants $C,\bar\epsilon_0>0$, common to all these processes and patience levels, such that for every $\epsilon\in(0,\bar\epsilon_0)$ and every such process, $\mathbb E_\delta[\hat d(p^*)]$ exists for small $\delta$, $\lim_{\delta\to0}\mathbb E[\hat d(p^*)]$ exists, and
--   $$\Big|\lim_{\delta\to0}\mathbb E[\hat d(p^*)]-d(p^*)\Big|\le C\epsilon.$$
--   The paper's constant $C$ is called `Cb` in Lean, to avoid a clash with the sales $C_t$.
--
--   Differences from the source:
--   - encoding: prices are nonnegative (pp. 10, 13); p* unrestricted → 0 < p*; reason: for p* = 0 no design with ϵ > 0 has nonnegative prices, so the condition only excludes undefined designs; the upper bound p̄ is any constant ≥ p*
--   - encoding: Definition 1 quantifies over the price perturbation bound ϵ̄ = p* − p(2) = 2ϵ (13) → quantifies over the adjacent gap ϵ < ϵ1; reason: ϵ̄ < ϵ1 iff ϵ < ϵ1/2, so the two forms are equivalent after rescaling ϵ1
--   - reading: fixed post-experiment price beliefs, arbitrary (p. 14) → post-experiment beliefs arbitrary and allowed to depend on the design (S, q, δ); reason: Assumption 5 ties beliefs to the design, and the paper's own construction (proof of Theorem 3, p. 34) uses buyers who believe the current two-price randomization continues after the experiment; Lemma 2's bound is uniform in beliefs
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Lemma 3, p. 37 (proof pp. 38–39)

import Mathlib
import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators

namespace SwitchbackFLD

open Filter Topology

/-- **Lemma 3** (Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with
Forward-Looking Demand, arXiv:2410.14904v2, Lemma 3, p. 37). Under the assumptions of
Theorem 4, suppose the buyers have homogeneous patience level `γ`. The estimator in
Equation (19) is an asymptotically unbiased estimator of `d(p*)`. Moreover, there are constants
`C, ϵ̄0 > 0`, common to the admissible demand-generating processes and patience levels, such
that for every `ϵ < ϵ̄0`, `|lim_{δ→0} E[d̂(p*)] − d(p*)| ≤ Cϵ`.

**Formalization Note.** Three-price design `S = (p*, p* − ϵ, p* − 2ϵ)` with fixed
`q = (q0, q1, q2)`, `q_i > 0`, `Σ q_i = 1`; `0 < p*` (nonnegative prices). The admissible
processes are those of Theorem 4's class (`InClass`, Assumptions 1–5 with common constants
`Γ, d0, ρ, ϵ0, H`, footnote 5) in which every buyer has one common patience `γ` (which may differ
between processes). The paper's constant `C` is renamed `Cb` (it would clash with the sales
`C_t`). `ϵ` is the adjacent gap; Definition 1's perturbation bound is `ϵ̄ = 2ϵ`, which only
rescales `ϵ1`. The second clause asserts that the limit exists and that `E[d̂]` exists for
small `δ`. -/
theorem lemma_3 (V Γ d0 ρ ϵ0 H pstar : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i)
    (hqsum : ∑ i, q i = 1) (hp : 0 < pstar) :
    AsympUnbiased q
        (fun P => InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar P ∧ ∃ γ : ℝ, ∀ ω, P.pat ω = γ)
        (estSameDay3 pstar q) (fun P => demandGradient P pstar) ∧
      ∃ Cb ϵbar0 : ℝ, 0 < Cb ∧ 0 < ϵbar0 ∧
        ∀ P : Population, (InClass (threeS pstar) q V Γ d0 ρ ϵ0 H pstar P ∧
            ∃ γ : ℝ, ∀ ω, P.pat ω = γ) →
          ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵbar0 →
            (∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable q δ (estSameDay3 pstar q P ϵ δ)) ∧
            ∃ L : ℝ, Tendsto (fun δ => swExp q δ (estSameDay3 pstar q P ϵ δ)) (𝓝[>] 0) (𝓝 L) ∧
              |L - demandGradient P pstar| ≤ Cb * ϵ := by sorry

end SwitchbackFLD
