-- Prove2me | Theorems.hex_a7.hex_be.Thm_WastefulSignaling_inequality_9
-- name    : WastefulSignaling.inequality_9
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:29.212852+00:00
-- url     : https://prove2.me/theorems/a7bef7da-7457-584a-8026-4c8e38fa85a2
-- title:
--   Labor market: NSV = σ/(β+σ)·GSV and separation beats pooling iff (9)
-- statement:
--   Let $\alpha>0$, $\gamma\in(0,1)$, $\beta=1/(1-\gamma)$, $s=\alpha^{1/(1-\gamma)}(\gamma^{\gamma/(1-\gamma)}-\gamma^{1/(1-\gamma)})$. Then $s>0$, $\beta>1$, and $\max_{x\ge0}(\alpha\hat\theta x^\gamma-x)=s\hat\theta^\beta$ for every $\hat\theta\ge0$. For every $\bar\theta$, $\sigma>0$, difficulty $D$ with $(s,\theta^\beta,D,\theta^{-\sigma})$ satisfying Assumption 1, every type distribution $\mu$ with full support on $\Theta$ and $E[\theta^\beta]<\infty$, and every separating equilibrium: $\mathrm{NSV}=\frac{\sigma}{\beta+\sigma}\mathrm{GSV}$, and $\mathrm{NSV}>\mathrm{PV}\iff\frac{\sigma}{\beta+\sigma}>\frac{(E\theta)^\beta}{E[\theta^\beta]}$ (9).
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - encoding: distribution with full support on Θ; E[θ^β] finite → probability measure μ with μ(Θᶜ) = 0 and positive mass on every ball around a point of Θ; θ ↦ θ^β integrable; reason: Lean convention for support and finiteness of the expectation
--   - reading: a firm believing the type has expectation θ̂ expects profit sθ̂^β (footnote 15) → IsGreatest of {αθ̂x^γ − x : x ≥ 0} is sθ̂^β for θ̂ ≥ 0, with 0 < s and 1 < β; reason: the firm's expected profit at the optimal investment, as computed in footnote 15
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Section 4, p. 12 (PDF p. 13), footnote 15

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative
import Definitions.hex_92.hex_f1.Def_WastefulSignaling_Isoelastic
import Definitions.hex_47.hex_d0.Def_WastefulSignaling_LaborMarket

open Set MeasureTheory
open scoped ENNReal

namespace WastefulSignaling

/-- **Inequality (9)** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Section 4, p. 12 (PDF p. 13), with footnote 15). With gross profit `αθx^γ − x` (`α > 0`,
`γ ∈ (0,1)`), a firm believing the agent's type has expectation `θ̂` expects a profit of `sθ̂^β`
with `s > 0` and `β = 1/(1 − γ) > 1`. With an isoelastic signaling cost, the waste formula (4)
implies `NSV = σ/(β + σ) · GSV`. Consequently, separation has higher net value than pooling if
and only if `σ/(β + σ) > (E[θ])^β/E[θ^β]` (9).

**Formalization Note.** Part 1: `s = laborStakes α γ > 0`, `β = laborElasticity γ > 1`, and for
every `θ̂ ≥ 0` the maximum over `x ≥ 0` of `αθ̂x^γ − x` is `sθ̂^β` (footnote 15). Part 2: for every
type space `[0, θ̄⟩`, every `σ > 0`, every difficulty `D` such that `(s, θ^β, D, θ^{−σ})`
satisfies Assumption 1, every type distribution `μ` with full support on `Θ` (`μ(Θᶜ) = 0` and
every ball around a point of `Θ` has positive mass) and `E[θ^β] < ∞`, and every separating
equilibrium `A`: `NSV = σ/(β + σ) · GSV`, and `NSV > PV ⟺ σ/(β + σ) > (E θ)^β/E[θ^β]`. -/
theorem inequality_9 (α γ : ℝ) (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < laborStakes α γ ∧ 1 < laborElasticity γ ∧
    (∀ θhat : ℝ, 0 ≤ θhat →
      IsGreatest ((fun x => firmProfit α γ θhat x) '' Ici 0)
        (laborStakes α γ * θhat ^ laborElasticity γ)) ∧
    ∀ (θbar : ℝ≥0∞) (σ : ℝ) (D A : ℝ → ℝ) (μ : Measure ℝ), 0 < σ → IsProbabilityMeasure μ →
      μ (typeSpace θbar)ᶜ = 0 →
      (∀ θ ∈ typeSpace θbar, ∀ ε : ℝ, 0 < ε → 0 < μ (Metric.ball θ ε)) →
      Integrable (fun θ => θ ^ laborElasticity γ) μ →
      IsMultiplicativeEnv θbar (laborStakes α γ) (fun t => t ^ laborElasticity γ) D
        (isoStrain σ) →
      IsSeparatingEqPure θbar (fun t => laborStakes α γ * t ^ laborElasticity γ)
        (mulCost D (isoStrain σ)) A →
      nsv μ (laborStakes α γ) (laborElasticity γ) (mulCost D (isoStrain σ)) A =
          σ / (laborElasticity γ + σ) * gsv μ (laborStakes α γ) (laborElasticity γ) ∧
        (pv μ (laborStakes α γ) (laborElasticity γ) <
            nsv μ (laborStakes α γ) (laborElasticity γ) (mulCost D (isoStrain σ)) A ↔
          (∫ θ, θ ∂μ) ^ laborElasticity γ / ∫ θ, θ ^ laborElasticity γ ∂μ <
            σ / (laborElasticity γ + σ)) := by sorry

end WastefulSignaling
