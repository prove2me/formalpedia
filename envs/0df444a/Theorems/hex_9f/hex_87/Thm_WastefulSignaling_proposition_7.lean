-- Prove2me | Theorems.hex_9f.hex_87.Thm_WastefulSignaling_proposition_7
-- name    : WastefulSignaling.proposition_7
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:46.415782+00:00
-- url     : https://prove2.me/theorems/9f874672-6005-56be-a605-a7b9a9ab82bc
-- title:
--   Non-multiplicative cost B(θ)h(D(a)/Q(θ)): waste h(x*(s))/s, constant in type
-- statement:
--   Let $V=sB$ ($s>0$) and $C(a,\theta)=B(\theta)h(D(a)/Q(\theta))$ for $\theta\in(0,\bar\theta\rangle$, $a\ge0$, with $(V,C)$ satisfying Assumption 1, $Q(0)=D(0)=h(0)=0$, $Q>0$ on $(0,\bar\theta\rangle$, $Q'>0$ on $(0,\bar\theta)$, $D'>0$ and $h'>0$ on $(0,\infty)$. If $\frac{d\ln B}{d\ln Q}=\lambda>0$ on $(0,\bar\theta)$ and $x^*>0$ is the unique positive solution of $xh'(x)=s\lambda$, then every separating equilibrium has $W^s(\theta)=h(x^*)/s$ for every $\theta\in(0,\bar\theta\rangle$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - encoding: d ln B(θ)/d ln Q(θ) = λ → Q(θ) > 0 on (0, θ̄⟩ and (B′/B)/(Q′/Q) = λ on (0, θ̄); reason: ln Q requires Q > 0; excludes only cases where the relative elasticity is undefined
--   - encoding: C(a,θ) = B(θ)·h(D(a)/Q(θ)) (18) → required for a ≥ 0 and θ ∈ (0, θ̄⟩; type 0's cost is the Assumption 1 limit; reason: D(a)/Q(0) is undefined since Q(0) = 0
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Proposition 7, p. 27 (PDF p. 28)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Proposition 7** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Proposition 7, p. 27 (PDF p. 28)). Assume `V(θ) = sB(θ)` and `C(a, θ) = B(θ) · h(D(a)/Q(θ))` (18),
where `Q(0) = D(0) = h(0) = 0` with `Q', D', h' > 0`. Denote the waste ratio at type `θ` under
stakes `s` by `W^s(θ)`. If the relative elasticity `d ln B(θ)/d ln Q(θ)` is constant at some
`λ > 0`, and if there is a unique solution `x*(s) > 0` for `x` in the equation `x h'(x) = sλ`,
then waste is `W^s(θ) = h(x*(s))/s`, which is constant over `θ > 0`.

**Formalization Note.** Assumption 1 for `(V, C)` is the paper's standing assumption (footnote 23
says it imposes single-crossing). Form (18) is required for `θ ∈ (0, θ̄⟩` and `a ≥ 0`; type 0's
cost is the Assumption-1 limit (`Q(0) = 0`). `Q' > 0` on `(0, θ̄)`, `D' > 0` and `h' > 0` on
`(0, ∞)` (with differentiability). `d ln Q` requires `Q > 0` on `(0, θ̄⟩` (hypothesis `hQpos`).
`d ln B/d ln Q = (B'/B)/(Q'/Q) = λ` on `(0, θ̄)`. `λ` is written `lam`. `A` is any separating
equilibrium. -/
theorem proposition_7 (θbar : ℝ≥0∞) (s : ℝ) (hs : 0 < s) (B D Q h : ℝ → ℝ)
    (C : ℝ → ℝ → ℝ≥0∞) (hA1 : Assumption1 θbar (fun t => s * B t) C)
    (hform : ∀ a, 0 ≤ a → ∀ θ ∈ posTypes θbar, C a θ = ENNReal.ofReal (B θ * h (D a / Q θ)))
    (hQ0 : Q 0 = 0) (hD0 : D 0 = 0) (hh0 : h 0 = 0)
    (hQpos : ∀ θ ∈ posTypes θbar, 0 < Q θ)
    (hQ' : ∀ θ ∈ interiorTypes θbar, DifferentiableAt ℝ Q θ ∧ 0 < deriv Q θ)
    (hD' : ∀ a, 0 < a → DifferentiableAt ℝ D a ∧ 0 < deriv D a)
    (hh' : ∀ x, 0 < x → DifferentiableAt ℝ h x ∧ 0 < deriv h x)
    (lam : ℝ) (hlam : 0 < lam)
    (hrel : ∀ θ ∈ interiorTypes θbar, (deriv B θ / B θ) / (deriv Q θ / Q θ) = lam)
    (xstar : ℝ) (hxstar : 0 < xstar) (hxeq : xstar * deriv h xstar = s * lam)
    (hxuniq : ∀ x, 0 < x → x * deriv h x = s * lam → x = xstar)
    (A : ℝ → ℝ) (hA : IsSeparatingEqPure θbar (fun t => s * B t) C A) :
    ∀ θ ∈ posTypes θbar, waste (fun t => s * B t) C A θ = h xstar / s := by sorry

end WastefulSignaling
