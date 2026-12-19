-- Prove2me | Theorems.hex_8a.hex_e4.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_not_monotone
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_not_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:07:06.3251+00:00
-- url     : https://prove2.me/theorems/8ae4b75c-63f3-5ee3-b558-1cad493251d3
-- title:
--   Multi-pollutant trial-and-error prices need not be monotone
-- statement:
--   With one pollutant, trial-and-error prices started at $0$ rise monotonically to the minimal implementing price. This example shows that with several pollutants the individual credit prices can move non-monotonically, even when the step size guarantees convergence.
--
--   Consider one commodity with demand $1$ and three parallel paths with travel times $\tau_p(x)=x_p$ (so $\mu=1$). There are two pollutants:
--
--   - path $0$ emits both, one unit each;
--   - path $1$ emits one unit of pollutant $1$ only;
--   - path $2$ is clean.
--
--   So $g_0=(1,0,0)$, $g_1=(1,1,0)$, $G_0(x)=x_0$ and $G_1(x)=x_0+x_1$. The budgets are $B=(3/10,\,1/5)$ and the step size is $\alpha=1/2$. Then:
--
--   1. $\tau$ is $1$-strongly monotone, and $\alpha(\|g_0\|^2+\|g_1\|^2)=3/2<2=2\mu$, so the step-size condition of the multi-pollutant convergence theorems holds;
--   2. for every choice of equilibria $x(l)\in\mathrm{WE}(\tau+l_0g_0+l_1g_1)$, the trial-and-error prices
--   $$\lambda_0=0,\qquad\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\tfrac12\big(G_j(x(\lambda_k))-B_j\big)\Big)$$
--   satisfy
--   $$\lambda_{1,0}=\tfrac1{60},\qquad\lambda_{1,1}=\tfrac7{30},\qquad\lambda_{2,0}=0.$$
--
--   At zero prices traffic splits evenly, which violates both budgets, so both prices rise. The large price on pollutant $1$ also drives traffic off path $0$, cutting pollutant $0$ below its budget, so its price falls back to $0$. Cross effects between pollutants thus make individual price paths non-monotone.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 5.3, pp. 33-34 (tradable credit schemes); Section 7 (Conclusion), p. 40 (robust pricing rules)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Multi-pollutant trial-and-error prices need not be monotone** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34,
tradable credit schemes; Section 7, p. 40, robust pricing rules). One commodity with demand `1`,
three parallel paths with `τ_p(x) = x_p` (`1`-strongly monotone), and two pollutants: path `0`
emits both (`g_0 = (1,0,0)`, `g_1 = (1,1,0)`), path `1` emits only pollutant `1`, path `2` is clean.
Budgets `B = (3/10, 1/5)`, step `α = 1/2`; then `α (‖g_0‖² + ‖g_1‖²) = 3/2 < 2 = 2μ`, so the
convergence theorems for multi-pollutant trial-and-error apply. Nevertheless, for every equilibrium
selection, the trial-and-error prices `λ₀ = 0`,
`λ_{k+1,j} = max(0, λ_{k,j} + α (G_j(x(λ_k)) − B_j))` satisfy `λ_{1,0} = 1/60`, `λ_{1,1} = 7/30`
and `λ_{2,0} = 0`: the price of pollutant `0` first rises and then falls back, unlike the monotone
single-pollutant iteration. -/
theorem section_7_multi_pollutant_trial_and_error_not_monotone :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip
    let g : Fin 2 → N.Path → ℝ := fun j ip =>
      if j = 0 then (if ip.2 = 0 then 1 else 0) else (if ip.2 = 2 then 0 else 1)
    let B : Fin 2 → ℝ := ![3 / 10, 1 / 5]
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      1 * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    (1 / 2 : ℝ) * ∑ j, ∑ ip, g j ip ^ 2 < 2 * 1 ∧
    ∀ xs : (Fin 2 → ℝ) → N.Flow,
      (∀ l : Fin 2 → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l) →
      ∀ lam : ℕ → Fin 2 → ℝ, lam 0 = 0 →
        (∀ k j, lam (k + 1) j =
          max 0 (lam k j + 1 / 2 * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) →
        lam 1 0 = 1 / 60 ∧ lam 1 1 = 7 / 30 ∧ lam 2 0 = 0 := by sorry

end CarbonPricingTraffic
