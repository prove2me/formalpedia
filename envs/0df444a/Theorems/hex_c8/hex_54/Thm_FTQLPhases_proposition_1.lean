-- Prove2me | Theorems.hex_c8.hex_54.Thm_FTQLPhases_proposition_1
-- name    : FTQLPhases.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:49.547143+00:00
-- url     : https://prove2.me/theorems/c8546b44-876f-5d84-8a00-817c9c5d5923
-- title:
--   Proposition 1 — the union of independent $\tau_1$- and $\tau_2$-bounded random sets is $(\tau_1+\tau_2)$-bounded
-- statement:
--   Let $\mathrm{pr}_1,\mathrm{pr}_2$ be probability distributions on index sets and $g,h$ map indices to finite subsets of a set $V$. If $\sum_{\alpha:g(\alpha)\supseteq A}\mathrm{pr}_1(\alpha)\le\tau_1^{|A|}$ and $\sum_{\beta:h(\beta)\supseteq A}\mathrm{pr}_2(\beta)\le\tau_2^{|A|}$ for all $A\subseteq V$ (B10), then for all $A\subseteq V$
--   $$\sum_{\alpha,\beta:\ g(\alpha)\cup h(\beta)\supseteq A}\mathrm{pr}_1(\alpha)\mathrm{pr}_2(\beta)\le(\tau_1+\tau_2)^{|A|}.\qquad(B11)$$
--
--   Differences from the source:
--   - encoding: probability distributions pr₁(α), pr₂(β); sums over indices → arbitrary index types, nonnegative weights with HasSum … 1; sums as tsum of the indicator-weighted families; reason: tsum of a nonnegative summable family is the series sum; finite index sets are a special case
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Proposition 1, p. 28 (Appendix B, Eqs. (B10)-(B11))

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Proposition 1, p. 28 (Appendix B, Eqs. (B10)-(B11)).
Probability distributions on arbitrary index types (sums are `tsum`s of nonnegative summable
families); `V` is any type and the supports are finite subsets.
-/

open Matrix

namespace FTQLPhases

/-- **Proposition 1.** If the support distributions of `g(α)` under `pr₁` and of `h(β)` under
`pr₂` are `τ₁`- and `τ₂`-bounded, the composite distribution over `g(α) ∪ h(β)` is
`(τ₁ + τ₂)`-bounded. -/
theorem proposition_1 {α β W : Type} [DecidableEq W] (pr₁ : α → ℝ) (pr₂ : β → ℝ)
    (h₁ : ∀ a, 0 ≤ pr₁ a) (h₂ : ∀ b, 0 ≤ pr₂ b) (hs₁ : HasSum pr₁ 1) (hs₂ : HasSum pr₂ 1)
    (g : α → Finset W) (h : β → Finset W) (τ₁ τ₂ : ℝ)
    (hg : ∀ A : Finset W, (∑' a, if A ⊆ g a then pr₁ a else 0) ≤ τ₁ ^ A.card)
    (hh : ∀ A : Finset W, (∑' b, if A ⊆ h b then pr₂ b else 0) ≤ τ₂ ^ A.card) :
    ∀ A : Finset W,
      (∑' p : α × β, if A ⊆ g p.1 ∪ h p.2 then pr₁ p.1 * pr₂ p.2 else 0) ≤ (τ₁ + τ₂) ^ A.card := by sorry

end FTQLPhases
