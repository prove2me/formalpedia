-- Prove2me | Theorems.hex_c8.hex_10.Thm_NSChernoff_appendix_step4_convex
-- name    : NSChernoff.appendix_step4_convex
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:29.677484+00:00
-- url     : https://prove2.me/theorems/c810591d-8784-542a-bb46-7871575ae6f6
-- title:
--   Appendix step 4 — H(s) = log ∫p1^s p0^{1−s}dμ is convex on (0,1) (log-convexity of A)
-- statement:
--   Let $P_0,P_1$ be probability measures on an arbitrary measurable space, $\mu=P_0+P_1$, $p_i=dP_i/d\mu$ and $A(s)=\int p_1^sp_0^{1-s}d\mu$. Then $H=\log A$ is convex on $(0,1)$: for all $s,t\in(0,1)$ and $\theta\in[0,1]$,
--   $$A(\theta s+(1-\theta)t)\le A(s)^\theta A(t)^{1-\theta}.$$
--
--   Differences from the source:
--   - encoding: H(s) = log A(s) is convex on (0,1) → A(θs + (1−θ)t) ≤ A(s)^θ · A(t)^{1−θ} in [0,∞] for s, t ∈ (0,1), θ ∈ [0,1]; reason: taking logs (an order isomorphism [0,∞] → [−∞,∞]) gives H(θs+(1−θ)t) ≤ θH(s) + (1−θ)H(t); when P0 ⊥ P1, A ≡ 0 and H ≡ −∞ on (0,1), which the multiplicative form also covers; no positivity premise is added
--   - encoding: p_i = dP_i/dμ, μ = P0 + P1, A(s) = ∫ p1^s p0^{1−s} dμ → p_i = P_i.rnDeriv (P0 + P1) (ENNReal-valued), A(s) = ∫⁻ p1^s · p0^{1−s} d(P0 + P1) with ENNReal powers (0^0 = 1); reason: the Radon–Nikodym derivative is the paper's density; 0^0 = 1 gives A(0) = A(1) = 1 exactly as on p. 11; same values
-- source:
--   arXiv:quant-ph/0607216v2, Convexity of H on (0,1) (Appendix, proof step 4, pp. 13-14)

import Mathlib
import Definitions.hex_47.hex_f1.Def_NSChernoff_Classical

open MeasureTheory
open scoped ENNReal

/-!
Convexity of `H(s) = log A(s)` on `(0, 1)`, Appendix, proof of Theorem 2.1, step 4, pp. 13–14, of
M. Nussbaum and A. Szkoła, arXiv:quant-ph/0607216v2, stated as log-convexity of
`A(s) = ∫ p1^s p0^{1−s} dμ` in multiplicative form (no positivity of `A` needed).
-/

namespace NSChernoff

/-- Appendix step 4: `H = log A` is convex on `(0, 1)`, i.e. for all `s, t ∈ (0, 1)` and
`θ ∈ [0, 1]`, `A(θ s + (1 − θ) t) ≤ A(s)^θ · A(t)^{1−θ}`. -/
theorem appendix_step4_convex {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] :
    ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      affinity P0 P1 (θ * s + (1 - θ) * t) ≤
        affinity P0 P1 s ^ θ * affinity P0 P1 t ^ (1 - θ) := by sorry

end NSChernoff
