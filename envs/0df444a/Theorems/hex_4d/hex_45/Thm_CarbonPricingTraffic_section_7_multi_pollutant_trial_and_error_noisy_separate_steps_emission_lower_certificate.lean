-- Prove2me | Theorems.hex_4d.hex_45.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_emission_lower_certificate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_emission_lower_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:27:43.129497+00:00
-- url     : https://prove2.me/theorems/4d455b19-80de-5e27-8bf8-792e1d725c87
-- title:
--   No unnecessary abatement: G_j(x(λ_n)) ≥ B_j − L_j(q^n R₀ + αV/(1 − q)) when λ*_j > 0
-- statement:
--   **No unnecessary abatement under noisy trial-and-error pricing: an explicit lower bound on emissions for pollutants with a positive equilibrium price.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator observes emissions with bounded errors: in period $k$ it observes $o_{k,j}$ with
--   $$\Bigl(\sum_jw_j\bigl(o_{k,j}-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}\le V\qquad\text{for all }k,$$
--   and, starting from $\lambda^0\ge0$, runs
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha w_j\bigl(o_{k,j}-B_j\bigr)\bigr\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\kappa>0$, $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$;
--   3. a bound on the initial error is known: $\|\lambda^0-\lambda^*\|_w\le R_0$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and $L_j=\|g_j\|\sqrt{C_w}/\mu$. Then for every period $n$ and every pollutant $j$ with $\lambda^*_j>0$,
--   $$G_j(x(\lambda^n))\ge B_j-L_j\Bigl(q^nR_0+\frac{\alpha V}{1-q}\Bigr).$$
--
--   For such pollutants complementary slackness gives $G_j(x^*)=B_j$, so the bound says that the scheme does not force emissions far below the cap: once the transient term $q^nR_0$ has decayed, the shortfall is at most $L_j\alpha V/(1-q)$, a quantity proportional to the measurement error. Together with the corresponding upper certificate it confines emissions to an explicit band around the cap.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Here $\|g_j\|=\bigl(\sum_{i,p}g_{j,(i,p)}^2\bigr)^{1/2}$ and $C_w=\sum_jw_j\|g_j\|^2$ are written out.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy weighted multi-pollutant trial-and-error pricing (observation error ≤ V, κ > 0), with q = √(1 − α κ), L_j = ‖g_j‖ √C_w / μ and ‖λ_0 − λ*‖_w ≤ R₀: for every n and every j with λ*_j > 0, G_j(x(λ_n)) ≥ B_j − L_j (q^n R₀ + α V / (1 − q)). -/
theorem section_7_multi_pollutant_trial_and_error_noisy_separate_steps_emission_lower_certificate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ) (hκ0 : 0 < κ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V)
    (R0 : ℝ) (hR0 : Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) ≤ R0) :
    ∀ n j, 0 < ls j → B j - Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ * (Real.sqrt (1 - α * κ) ^ n * R0 + α * V / (1 - Real.sqrt (1 - α * κ))) ≤
      Inst.totalExt (Inst.constExt g) j (xs (lam n)) := by sorry

end CarbonPricingTraffic
