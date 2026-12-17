-- Prove2me | Theorems.hex_be.hex_2b.Thm_WastefulSignaling_equation_7
-- name    : WastefulSignaling.equation_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:42.123866+00:00
-- url     : https://prove2.me/theorems/be2b344e-6e8e-5c6f-8c53-a0977e466f24
-- title:
--   G_θ is a CDF and W(θ) is the G_θ-average of β̃/(β̃+σ̃)
-- statement:
--   For every separating equilibrium of a multiplicative environment satisfying Assumption 1 and every $\theta\in(0,\bar\theta\rangle$: $G_\theta(0)=0$, $G_\theta(\theta)=1$, $G_\theta$ is continuous and nondecreasing on $[0,\theta]$ with $G_\theta(t)=\int_0^t g_\theta$, and $W(\theta)=\int_0^\theta\frac{\tilde\beta(t)}{\tilde\beta(t)+\tilde\sigma(t)}\,dG_\theta(t)=\int_0^\theta\frac{\tilde\beta(t)}{\tilde\beta(t)+\tilde\sigma(t)}g_\theta(t)\,dt$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - encoding: Gθ is a cumulative distribution function on [0, θ]; Stieltjes integral dGθ → G_θ(0) = 0, G_θ(θ) = 1, continuous and nondecreasing on [0, θ], G_θ(t) = ∫₀^t g_θ; the integral is written with the density g_θ; reason: footnote 10 gives the density and rewrites the integral with it; same quantity
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Equation (7), p. 9 (PDF p. 10), with G_θ on p. 8 and footnote 10

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Equation (7)** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Equation (7), p. 9 (PDF p. 10), with the definition of `G_θ` on p. 8 and footnote 10). Under
multiplicative costs, for `θ > 0`, `G_θ(t) = (B(t)/S(t))/(B(θ)/S(θ))` is a cumulative
distribution function on `[0, θ]`, and
`W(θ) = ∫₀^θ β̃(t)/(β̃(t) + σ̃(t)) dG_θ(t)`.

**Formalization Note.** For every separating equilibrium of every multiplicative environment
satisfying Assumption 1 and every `θ ∈ (0, θ̄⟩`. "`G_θ` is a CDF on `[0, θ]`" is: `G_θ(0) = 0`,
`G_θ(θ) = 1`, `G_θ` is continuous and nondecreasing on `[0, θ]`, and `G_θ(t) = ∫₀^t g_θ` with the
density `g_θ = (B/S)'/(B(θ)/S(θ))` of footnote 10. The Stieltjes integral `∫ … dG_θ` is written
with that density, `∫₀^θ (β̃/(β̃ + σ̃)) g_θ`, as footnote 10 does. -/
theorem equation_7 (θbar : ℝ≥0∞) (s : ℝ) (B D : ℝ → ℝ) (S : ℝ → ℝ≥0∞)
    (henv : IsMultiplicativeEnv θbar s B D S) (A : ℝ → ℝ)
    (hA : IsSeparatingEqPure θbar (fun t => s * B t) (mulCost D S) A)
    (θ : ℝ) (hθ : θ ∈ posTypes θbar) :
    wasteWeightCDF B S θ 0 = 0 ∧ wasteWeightCDF B S θ θ = 1 ∧
    ContinuousOn (wasteWeightCDF B S θ) (Icc 0 θ) ∧
    MonotoneOn (wasteWeightCDF B S θ) (Icc 0 θ) ∧
    (∀ t ∈ Icc 0 θ, wasteWeightCDF B S θ t = ∫ u in (0 : ℝ)..t, wasteWeightDensity B S θ u) ∧
    waste (fun t => s * B t) (mulCost D S) A θ =
      ∫ t in (0 : ℝ)..θ, benefitElasticity B t / (benefitElasticity B t + strainElasticity S t) *
        wasteWeightDensity B S θ t := by sorry

end WastefulSignaling
