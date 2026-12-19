-- Prove2me | Theorems.hex_75.hex_67.Thm_PriorAgnosticAgg_Reg01_one_sided_bands
-- name    : PriorAgnosticAgg.Reg01_one_sided_bands
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:25:53.405229+00:00
-- url     : https://prove2.me/theorems/7567c63a-ee19-559b-907a-8d019505ec05
-- title:
--   States $\{0,1\}$: one-sided quadratic bands, threshold $0.63$, weighted exponential means
-- statement:
--   **Known states $\{0,1\}$: one-sided quadratic bands, the clipped threshold, and weighted exponential means.** Fix the state space to $\Theta=\{0,1\}$ and allow arbitrary (possibly correlated) information structures. Let $\mathrm{Reg}_{\{0,1\}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over this class; every $f$ has $\mathrm{Reg}_{\{0,1\}}(f)\ge\tfrac14$. Write $A=(x_1+x_2)/2$ and $d=x_1-x_2$.
--
--   1. Every measurable $f$ with $A\le f\le\min\{1,A+\tfrac{31}{50}d^2\}$ on $[0,1]^2$ has $\mathrm{Reg}_{\{0,1\}}(f)=\tfrac14$.
--   2. Every measurable $f$ with $\max\{0,A-\tfrac{31}{50}d^2\}\le f\le A$ on $[0,1]^2$ has $\mathrm{Reg}_{\{0,1\}}(f)=\tfrac14$.
--   3. For $\kappa\ge\tfrac{63}{100}$, $\mathrm{Reg}_{\{0,1\}}\bigl(\min\{1,A+\kappa d^2\}\bigr)>\tfrac14$.
--   4. For $w\in[0,1]$ and $0<|k|\le3$, the weighted exponential mean $E_{k,w}=\tfrac1k\log(we^{kx_1}+(1-w)e^{kx_2})$ has $\mathrm{Reg}_{\{0,1\}}(E_{k,w})=\tfrac14$.
--
--   So these general-structure results stay exact when the two possible states are known to be $0$ and $1$.
--
--   **Formalization Note.** $\mathrm{Reg}_{\{0,1\}}$ is `Reg f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4, hard instance with Theta = {0,1}

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg01_one_sided_bands :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        (x₁ + x₂) / 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2 + 31 / 50 * (x₁ - x₂) ^ 2 ∧ f x₁ x₂ ≤ 1) →
      Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        0 ≤ f x₁ x₂ ∧ (x₁ + x₂) / 2 - 31 / 50 * (x₁ - x₂) ^ 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) →
      Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ κ : ℝ, 63 / 100 ≤ κ →
      ((1 / 4 : ℝ) : EReal) < Reg.{u} (fun x₁ x₂ => min 1 ((x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)) ∧
    (∀ w k : ℝ, 0 ≤ w → w ≤ 1 → k ≠ 0 → |k| ≤ 3 →
      Reg.{u} (fun x₁ x₂ => Real.log (w * Real.exp (k * x₁) + (1 - w) * Real.exp (k * x₂)) / k)
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) := by sorry
end PriorAgnosticAgg
