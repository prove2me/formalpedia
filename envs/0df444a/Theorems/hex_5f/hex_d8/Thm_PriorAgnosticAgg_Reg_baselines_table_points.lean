-- Prove2me | Theorems.hex_5f.hex_d8.Thm_PriorAgnosticAgg_Reg_baselines_table_points
-- name    : PriorAgnosticAgg.Reg_baselines_table_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:48:43.007854+00:00
-- url     : https://prove2.me/theorems/5fd8f2d3-a590-58b3-b2b9-3c01f18b4e99
-- title:
--   Certified worst-case regret of the baselines of Tables 2 and 4
-- statement:
--   Tables 2 and 4 compare the proposed aggregator with baseline schemes, by their worst-case regret over conditionally independent structures. Table 2 covers unknown state spaces, $\mathrm{Reg}_{\Pi^{CI}}$; Table 4 covers the known state space $\{0,1\}$, $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}$. Write
--   $$g(\mu,x_1,x_2)=\frac{x_1x_2(1-\mu)}{x_1x_2(1-\mu)+(1-x_1)(1-x_2)\mu}$$
--   for the Bayesian forecast with prior mean $\mu$. The baselines are:
--
--   * Simple Averaging $\frac{x_1+x_2}{2}$;
--   * Average Prior $g(\bar x,x_1,x_2)$ with $\bar x=\frac{x_1+x_2}{2}$;
--   * Heuristic Prior $g(\tilde p,x_1,x_2)$ with $\tilde p=0.49(x_1+x_2)+0.02\cdot\mathbb 1[x_1+x_2>1]$;
--   * Kong et al. (2024) with $\hat\lambda=0.8$ and prior proxy $\bar x$ (Eqn. (7)).
--
--   This theorem certifies the following lower bounds on the worst-case regret itself:
--
--   1. $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[\text{Simple Averaging}]\ge\tfrac1{16}=0.0625$ (Tables 2 and 4);
--   2. $\mathrm{Reg}_{\Pi^{CI}}[\text{Average Prior}]\ge0.03106$ (Table 2: $0.0311$);
--   3. $\mathrm{Reg}_{\Pi^{CI}}[\text{Heuristic Prior}]\ge0.03028$ (Table 2: $0.0303$);
--   4. $\mathrm{Reg}_{\Pi^{CI}}[\text{Kong et al., }\hat\lambda=0.8]\ge0.032$ (Table 2 reports $0.0298$; the certified value is larger);
--   5. $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[\text{Average Prior}]\ge0.02599$ (Table 4: $0.0260$);
--   6. $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[\text{Heuristic Prior}]\ge0.02498$ (Table 4: $0.0250$).
--
--   Since $\Pi^{CI}_{\{0,1\}}\subset\Pi^{CI}$, items 1, 5 and 6 also bound $\mathrm{Reg}_{\Pi^{CI}}$. Every baseline is thus strictly worse than the proposed aggregator's $0.025512$ (Theorem 3.2) in the unknown-state setting, and than $0.022599$ (Proposition 3.5) in the known-state setting.
--
--   **Formalization Note** $\mathrm{Reg}_{\Pi^{CI}}$ is `RegCI`, the known-state class is `fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1`, and values are in `EReal`. The aggregators are written as explicit lambda terms; real powers are `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Table 2 (p. 13) and Table 4 (p. 16), with the baseline schemes of Arieli et al. (2018) listed on p. 12 and Eqn. (7) of Kong et al. (2024), p. 13

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
namespace PriorAgnosticAgg
theorem Reg_baselines_table_points :
    ((1 / 16 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => (x₁ + x₂) / 2)
      (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    (((3106 : ℝ) / 100000 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2))) ∧
    (((3028 : ℝ) / 100000 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)) ∧
    (((32 : ℝ) / 1000 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * (0.8:ℝ) - 1) * (1 - x₁) * (1 - x₂))) ∧
    (((2599 : ℝ) / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
        (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2)))
      (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    (((2498 : ℝ) / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
