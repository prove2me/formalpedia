-- Prove2me | Theorems.hex_7a.hex_61.Thm_CarbonPricingTraffic_lemma_4_1_abatement_cost
-- name    : CarbonPricingTraffic.lemma_4_1_abatement_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:00:46.234371+00:00
-- url     : https://prove2.me/theorems/7a61ec89-184c-59e8-baf1-648b0728b976
-- title:
--   Abatement-cost sandwich of Lemma 4.1 for monotone travel times
-- statement:
--   This is the chain of inequalities in the proof of Lemma 4.1, extended from travel times with a convex potential to **monotone** travel times, and stated for arbitrary prices.
--
--   Consider a single externality class with constant factors $g^0_{i,p}$, so $G(x)=\sum_{i,p}g^0_{i,p}x_{i,p}$. Let $\tau$ be monotone on the feasible set $F$:
--   $$\langle\tau(x)-\tau(y),x-y\rangle\ge0\qquad\text{for all }x,y\in F.$$
--   Let $\lambda_1,\lambda_2\in\mathbb R$ be prices and let $x^1\in\mathrm{WE}(\lambda_1)$ and $x^2\in\mathrm{WE}(\lambda_2)$ be Wardrop equilibria. Then:
--
--   1. The travel-time change, measured at either equilibrium, is sandwiched between the two priced externality changes:
--   $$\lambda_1\bigl(G(x^1)-G(x^2)\bigr)\;\le\;\langle\tau(x^1),x^2-x^1\rangle\;\le\;\langle\tau(x^2),x^2-x^1\rangle\;\le\;\lambda_2\bigl(G(x^1)-G(x^2)\bigr).$$
--   2. If $\tau$ is constant on $F$ (fixed travel times), the change of the total travel time $T(x)=\langle\tau(x),x\rangle$ satisfies
--   $$\lambda_1\bigl(G(x^1)-G(x^2)\bigr)\;\le\;T(x^2)-T(x^1)\;\le\;\lambda_2\bigl(G(x^1)-G(x^2)\bigr).$$
--
--   In the paper's proof of Lemma 4.1 (convex potential $\Phi$), the potential change $\Phi(x^1)-\Phi(x^2)$ is bounded above by $\lambda_1(G(x^2)-G(x^1))$ and below by $\lambda_2(G(x^2)-G(x^1))$. Here the linearized travel-time changes play the role of the potential change. The chain reads as an abatement-cost statement: reducing the externality by $\Delta G=G(x^1)-G(x^2)$ costs at least $\lambda_1\Delta G$ and at most $\lambda_2\Delta G$ in travel time. For $\lambda_1<\lambda_2$ it yields $(\lambda_2-\lambda_1)\Delta G\ge0$, which is the monotonicity of Lemma 4.1.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 4.1, p. 25 (the two inequalities on the potential difference), extended to monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Abatement-cost sandwich: the inequalities of the proof of Lemma 4.1 for monotone travel
times** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, proof of Lemma 4.1, p. 25: `Φ(x¹) − Φ(x²) ≤ λ₁ (G(x²) − G(x¹))` and
`Φ(x¹) − Φ(x²) ≥ λ₂ (G(x²) − G(x¹))`, with the potential difference replaced by the linearized
travel-time change). Let `τ` be monotone on `F`, let the single externality class have constant
factors `g0`, and let `x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)` for arbitrary prices `λ₁, λ₂`. Then
`λ₁ (G(x₁) − G(x₂)) ≤ ⟨τ(x₁), x₂ − x₁⟩ ≤ ⟨τ(x₂), x₂ − x₁⟩ ≤ λ₂ (G(x₁) − G(x₂))`.
If moreover `τ` is constant on `F` (fixed travel times), the change of total travel time
`T(x) = ⟨τ(x), x⟩` satisfies `λ₁ (G(x₁) − G(x₂)) ≤ T(x₂) − T(x₁) ≤ λ₂ (G(x₁) − G(x₂))`. -/
theorem lemma_4_1_abatement_cost (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ g0 l₁) (hx₂ : x₂ ∈ N.WE1 τ g0 l₂) :
    (l₁ * (N.G1 g0 x₁ - N.G1 g0 x₂) ≤ ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) ∧
      ∑ ip, τ x₁ ip * (x₂ ip - x₁ ip) ≤ ∑ ip, τ x₂ ip * (x₂ ip - x₁ ip) ∧
      ∑ ip, τ x₂ ip * (x₂ ip - x₁ ip) ≤ l₂ * (N.G1 g0 x₁ - N.G1 g0 x₂)) ∧
    ((∀ x ∈ N.feasible, ∀ y ∈ N.feasible, τ x = τ y) →
      l₁ * (N.G1 g0 x₁ - N.G1 g0 x₂) ≤ ∑ ip, τ x₂ ip * x₂ ip - ∑ ip, τ x₁ ip * x₁ ip ∧
      ∑ ip, τ x₂ ip * x₂ ip - ∑ ip, τ x₁ ip * x₁ ip ≤ l₂ * (N.G1 g0 x₁ - N.G1 g0 x₂)) := by sorry

end CarbonPricingTraffic
