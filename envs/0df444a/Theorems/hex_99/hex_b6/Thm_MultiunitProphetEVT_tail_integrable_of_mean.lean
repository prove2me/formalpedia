-- Prove2me | Theorems.hex_99.hex_b6.Thm_MultiunitProphetEVT_tail_integrable_of_mean
-- name    : MultiunitProphetEVT.tail_integrable_of_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:08:51.832263+00:00
-- url     : https://prove2.me/theorems/99b68515-2a75-533c-8eef-626e2d052515
-- title:
--   Finite mean $\Rightarrow$ $\bar F$ integrable on $(c,\infty)$
-- statement:
--   Let $X$ be a real random variable with law $\mu$, distribution function $F$ and tail $\bar F=1-F$. If $\mathbb E|X|<\infty$, then for every $c\in\mathbb R$
--
--   $$\int_c^\infty \bar F(u)\,du<\infty ,$$
--
--   that is, $\bar F$ is Lebesgue integrable on the half-line $(c,\infty)$.
--
--   This is the integrability half of the tail formula $\mathbb E[(X-c)^+]=\int_c^\infty\bar F(u)\,du$. It is used whenever a prophet or policy value is split into a bulk part and a tail part $\int_s^\infty\bar F$.
-- source:
--   Tail-probability (layer-cake) formula E[(X−c)⁺] = ∫_c^∞ P(X > u) du; used throughout Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Sections 3–6 (the integrals ∫_{F←(1−k/n)}^{x*} F̄(u) du of Lemma 6.6, p. 13).

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Set

/-- **Integrable tail.** If `X ∼ μ` has a finite mean, then `F̄ = 1 − F` is integrable on every
half-line `(c, ∞)`. -/
theorem tail_integrable_of_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (c : ℝ) : IntegrableOn (tailF μ) (Ioi c) := by sorry

end MultiunitProphetEVT
