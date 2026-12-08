-- Prove2me | Theorems.hex_7a.hex_1e.Thm_RedundancyFreeHam_lemma_1
-- name    : RedundancyFreeHam.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:47.79043+00:00
-- url     : https://prove2.me/theorems/7a1e392f-16ab-5598-a194-144252735f14
-- title:
--   Lemma 1: $F_b\le e^{16}e^{b^2/2}$ and $\mathbb E_{\mu^\sigma_b}\phi\le\delta_b\to0$
-- statement:
--   There is a function $\delta_b\to0$ as $b\to\infty$ such that for every $b>0$ the isolated-block chord partition function satisfies
--
--   $$F_b\le B_0e^{b^2/2},\qquad B_0=e^{16},$$
--
--   and, for both phases $\sigma\in\{X,Z\}$, the mean probability that a fresh chord avoids the chords of family $\sigma$, under the conditional law $\mu^\sigma_b$ of phase $\sigma$, satisfies
--
--   $$\mathbb E_{\mu^\sigma_b}\phi\le\delta_b\qquad(44).$$
--
--   The first bound controls the onsite weight of a block; the second bounds the gain from an interaction that disagrees with the phase of a block in the upper bound (46)-(47).
--
--   Differences from the source:
--   - generalization: δ_b → 0 as b → ∞, b the positive integer of (36) → the bounds for every real b > 0 and δ → 0 along the reals; reason: the chord model is defined for every intensity b²/2; the integer case is the restriction
--   - reading: a tie rule using the cyclic endpoint order rooted at a uniformly selected endpoint → the component of the first endpoint (increasing coordinate modulo one from the root) that belongs to a largest component; reason: the paper requires only a rule depending on the rooted pairing (Appendix B, p. 34); this is such a rule
--   - encoding: F_b and the integrals defining μ^σ_b → values in [0, ∞]; reason: Lean convention; the masses are finite, so the bounds have the same content
-- source:
--   arXiv:2610.03697v1, Lemma 1, p. 15 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Lemma 1, Eq. (44), p. 15; Appendix B, pp. 33-34)

import Mathlib
import Definitions.hex_50.hex_a3.Def_RedundancyFreeHam_Chord

namespace RedundancyFreeHam

/-- **Lemma 1** (arXiv:2610.03697v1, p. 15; proved in Appendix B). There is a function `δ_b → 0`
as `b → ∞` such that, for every `b > 0`, the isolated-block chord partition function satisfies
`F_b ≤ B_0 e^{b²/2}` with `B_0 = e^{16}`, and for both phases `σ ∈ {X, Z}` the mean avoidance
probability under the conditional law of phase `σ` satisfies `E_{μ^σ_b} ϕ ≤ δ_b`. -/
theorem lemma_1 : ∃ δ : ℝ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
    ∀ b : ℝ, 0 < b →
      blockF b ≤ ENNReal.ofReal (Real.exp 16 * Real.exp (b ^ 2 / 2)) ∧
      ∀ σ : Fin 2, phaseMeanAvoid b σ ≤ ENNReal.ofReal (δ b) := by sorry

end RedundancyFreeHam
