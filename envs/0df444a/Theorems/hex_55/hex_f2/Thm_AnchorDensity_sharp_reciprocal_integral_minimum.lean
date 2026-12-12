-- Prove2me | Theorems.hex_55.hex_f2.Thm_AnchorDensity_sharp_reciprocal_integral_minimum
-- name    : AnchorDensity.sharp_reciprocal_integral_minimum
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T11:11:30.355669+00:00
-- url     : https://prove2.me/theorems/55f2678a-7d4d-59c9-aaa4-7a519f074478
-- title:
--   The sharp budget-constrained minimum for a reciprocal-density integral
-- statement:
--   On a measure space, let $a\geq 0$ be an objective weight and $c>0$ a cost per unit of density, almost everywhere. Fix a budget $B>0$. Suppose $\sqrt{ac}$ is integrable with $S=\int\sqrt{ac}\,d\mu>0$.
--
--   An admissible density $\rho$ is nonnegative almost everywhere and positive almost everywhere on $\{a>0\}$. Its weighted cost $c\rho$ and objective integrand $a/\rho$ are integrable, with $\int c\rho\,d\mu=B$. Set $0/0=0$ on the set where $a=\rho=0$.
--
--   The sharp minimum of $\int (a/\rho)\,d\mu$ is $S^2/B$. The density
--   $$\rho_*(x)=\frac{B}{S}\sqrt{\frac{a(x)}{c(x)}}$$
--   is admissible and attains the minimum. An admissible density attains equality exactly when it equals $\rho_*$ almost everywhere.
--
--   With $a=qw^2$ and $q,w\geq 0$, the minimizing profile is proportional to $w\sqrt{q/c}$. Taking $c=1$ gives the profile $w\sqrt q$ at fixed total density. In the anchor-placement model, the reciprocal-density objective is supplied by the dense-grid Brownian-bridge approximation in *Anytime prime-count audits and exact endpoint anchors*, §3 (Lean handoff R8).
-- source:
--   Anytime prime-count audits and exact endpoint anchors, §3, “Place spectral anchors for the actual query distribution” (Lean handoff R8).

import Mathlib

open MeasureTheory

theorem AnchorDensity.sharp_reciprocal_integral_minimum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a c : α → ℝ) (B : ℝ)
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hc : ∀ᵐ x ∂μ, 0 < c x)
    (hNormalizer : Integrable (fun x => √(a x * c x)) μ)
    (hS : 0 < ∫ x, √(a x * c x) ∂μ) (hB : 0 < B) :
    let S := ∫ x, √(a x * c x) ∂μ
    let ρ₀ : α → ℝ := fun x => B / S * √(a x / c x)
    let objective : (α → ℝ) → ℝ := fun ρ => ∫ x, a x / ρ x ∂μ
    let admissible : (α → ℝ) → Prop := fun ρ =>
      (∀ᵐ x ∂μ, 0 ≤ ρ x) ∧
      (∀ᵐ x ∂μ, 0 < a x → 0 < ρ x) ∧
      Integrable (fun x => a x / ρ x) μ ∧
      Integrable (fun x => c x * ρ x) μ ∧
      (∫ x, c x * ρ x ∂μ) = B
    admissible ρ₀ ∧ objective ρ₀ = S ^ 2 / B ∧
      ∀ ρ, admissible ρ → S ^ 2 / B ≤ objective ρ ∧
        (objective ρ = S ^ 2 / B ↔ ρ =ᵐ[μ] ρ₀) := by sorry
