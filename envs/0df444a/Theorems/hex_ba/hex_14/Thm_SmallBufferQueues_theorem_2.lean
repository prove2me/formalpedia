-- Prove2me | Theorems.hex_ba.hex_14.Thm_SmallBufferQueues_theorem_2
-- name    : SmallBufferQueues.theorem_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:34.707482+00:00
-- url     : https://prove2.me/theorems/ba1471cd-ed61-5666-9679-2d394ef74fe5
-- title:
--   Theorem 2 (Pemantle–Rosenthal): negative drift and bounded p-th increment moments bound E[X_t^r] (corrected: X_0 ≤ x_0, M depends on x_0)
-- statement:
--   Let $X_0,X_1,\dots$ be nonnegative random variables adapted to a filtration $(\mathcal F_t)$ (the history). Suppose (1) there are $\alpha,\beta>0$ with $\mathbb E[X_{t+1}-X_t\mid\mathcal F_t]<-\alpha$ almost surely on $\{X_t\ge\beta\}$; (2) there are $p>2$ and $\theta>0$ with $\mathbb E[|X_{t+1}-X_t|^p\mid\mathcal F_t]\le\theta$ almost surely; and $X_0\le x_0$ almost surely. Then for every $0<r<p-1$ there is a constant $M=M(\alpha,\beta,\theta,p,r,x_0)$, not depending on $t$ or on the sequence, with $\mathbb E[X_t^r]\le M$ for all $t$.
--
--   Differences from the source:
--   - correction: no condition on X_1; M = M(α, β, θ, p, r) → X 0 ≤ x₀ almost surely; M = M(α, β, θ, p, r, x₀); reason: false as printed: X_0 = c, X_{t+1} = X_t − 2α while X_t ≥ β = 2α (then constant) satisfies (1) and (2) with θ = (2α)^p, but E[X_0^r] = c^r is unbounded in c; an initial bound is the standard repair and covers the paper's use (the potential starts at 0); see DISPROOF.md
--   - reading: E[X_{t+1} − X_t | F_t & X_t ≥ β] < −α, F_t the history until period t → almost surely on {X t ≥ β}, μ[X (t+1) − X t | ℱ t] < −α, for a filtration ℱ to which X is adapted; reason: the conditional expectation given F_t restricted to the event; the history is any filtration containing X's past (the proof of Theorem 1 uses the full system history)
--   - encoding: X_1, X_2, … → X 0, X 1, … (ℕ-indexed from 0); reason: index shift only
--   - encoding: E[|X_{t+1} − X_t|^p | F_t] ≤ θ → Integrable |X (t+1) − X t|^p and μ[|X (t+1) − X t|^p | ℱ t] ≤ θ a.s.; reason: hypothesis (2) implies integrability (take expectations); Lean's condExp needs it to be meaningful
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Theorem 2, p. 5

import Mathlib

/-!
Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2,
Theorem 2, p. 5 (quoted from Pemantle and Rosenthal [1999]).
-/

namespace SmallBufferQueues

open MeasureTheory ProbabilityTheory

/-- **Theorem 2** (arXiv:2502.08898v2, p. 5; Pemantle–Rosenthal), with an initial bound.
Let `X 0, X 1, …` be nonnegative random variables adapted to a filtration `ℱ` (the history), with
(1) `α, β > 0` such that, almost surely on `{X t ≥ β}`, `E[X (t+1) − X t | ℱ t] < −α`, and
(2) `p > 2`, `θ > 0` such that `E[|X (t+1) − X t|^p | ℱ t] ≤ θ` almost surely.
If moreover `X 0 ≤ x₀` almost surely, then for every `0 < r < p − 1` there is a constant
`M = M(α, β, θ, p, r, x₀)`, chosen before the sequence, with `E[(X t)^r] ≤ M` for all `t`.

Formalization Note: the source states the theorem without any condition on the first variable and
with `M = M(α, β, θ, p, r)`; that is false (a deterministic `X 0 = c` decreasing by `α` per step
meets (1)–(2) and has `E[(X 0)^r] = c^r`), so the bound `X 0 ≤ x₀` is added and `M` may depend on
`x₀` (correction). The sequence is indexed from `0`. The conditional `p`-th moment is assumed to
exist (`Integrable`), which the source's hypothesis (2) implies. -/
theorem theorem_2 (α β θ p r x₀ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hp : 2 < p)
    (hr : 0 < r) (hrp : r < p - 1) :
    ∃ M : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (X : ℕ → Ω → ℝ),
      StronglyAdapted ℱ X →
      (∀ t ω, 0 ≤ X t ω) →
      (∀ᵐ ω ∂μ, X 0 ω ≤ x₀) →
      (∀ t, Integrable (fun ω => |X (t + 1) ω - X t ω| ^ p) μ) →
      (∀ t, ∀ᵐ ω ∂μ, β ≤ X t ω → (μ[fun ω => X (t + 1) ω - X t ω | ℱ t]) ω < -α) →
      (∀ t, ∀ᵐ ω ∂μ, (μ[fun ω => |X (t + 1) ω - X t ω| ^ p | ℱ t]) ω ≤ θ) →
      ∀ t, ∫ ω, X t ω ^ r ∂μ ≤ M := by sorry

end SmallBufferQueues
