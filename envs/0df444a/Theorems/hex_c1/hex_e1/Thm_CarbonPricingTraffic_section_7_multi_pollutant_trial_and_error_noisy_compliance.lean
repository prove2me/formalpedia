-- Prove2me | Theorems.hex_c1.hex_e1.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_compliance
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_compliance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:50:29.189009+00:00
-- url     : https://prove2.me/theorems/c1e1a88e-67c5-5b7b-9c16-2eabc515b715
-- title:
--   Noisy multi-pollutant trial-and-error pricing meets feasible budgets asymptotically in true and measured emissions
-- statement:
--   **Noisy multi-pollutant trial-and-error pricing meets every feasible budget asymptotically, in true and in measured emissions.**
--
--   Let $\tau$ be continuous and $\mu$-strongly monotone on the set $F$ of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Assume some feasible flow respects every budget (a feasible budget in the sense of Definition 2.2). For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$.
--
--   Instead of the true emissions $G_j(x(\lambda_k))$, the regulator observes measurements $o_{k,j}$ and updates, from any $\lambda_0\ge0$,
--   $$\lambda_{k+1,j}=\max\big(0,\ \lambda_{k,j}+\alpha(o_{k,j}-B_j)\big),\qquad \alpha\sum_j\|g_j\|^2<2\mu .$$
--   Assume the measurement errors
--   $$\nu_k=\Big(\sum_j\big(o_{k,j}-G_j(x(\lambda_k))\big)^2\Big)^{1/2}$$
--   are summable. Then there is a market equilibrium $(\bar\lambda,\bar x)$, with $\bar\lambda\ge0$, $\bar x\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, $G_j(\bar x)\le B_j$ and $\bar\lambda_j(G_j(\bar x)-B_j)=0$, such that:
--
--   1. the true emissions converge: $G_j(x(\lambda_k))\to G_j(\bar x)\le B_j$ for every $j$;
--   2. the measured emissions converge to the same limits: $o_{k,j}\to G_j(\bar x)$ for every $j$;
--   3. compliance holds asymptotically for both: for every $\varepsilon>0$, from some round on, $G_j(x(\lambda_k))\le B_j+\varepsilon$ and $o_{k,j}\le B_j+\varepsilon$ for all $j$ simultaneously.
--
--   The second and third items matter in practice. The regulator only sees the measurements, and this result guarantees that both the measurements and the unobserved true emissions eventually comply with the caps, up to any tolerance.
--
--   **Formalization Note** Equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`; budget feasibility is `Inst.Respects`. Summability is Mathlib's `Summable` for the real sequence $\nu_k$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Definition 2.2, p. 9; Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes); Section 7 (Conclusion), p. 40 (robust pricing rules; several pollutants)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy multi-pollutant trial-and-error pricing with summable measurement errors achieves asymptotic compliance: true and measured emissions both converge to the emissions of a budget-respecting market equilibrium. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_compliance (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * (obs k j - B j)))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      N.Respects (Inst.constExt g) B xb ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) = 0) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ j,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε ∧ obs k j ≤ B j + ε := by sorry

end CarbonPricingTraffic
