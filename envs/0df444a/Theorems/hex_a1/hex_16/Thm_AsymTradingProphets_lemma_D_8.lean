-- Prove2me | Theorems.hex_a1.hex_16.Thm_AsymTradingProphets_lemma_D_8
-- name    : AsymTradingProphets.lemma_D_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:13.624021+00:00
-- url     : https://prove2.me/theorems/a116e971-e503-5c82-8779-3ec764d62ae4
-- title:
--   Lemma D.8 — for the lazy walk of Lemma D.7, E[M̃⁻_T] ≤ ᾱT/B + E[X̃_T]
-- statement:
--   Lemma D.8 (arXiv:2607.01516v1, p. 35). For the lazy walk $\tilde X$ of Lemma D.7 with step probability $a\in[0,1/2]$, capacity $B\ge1$ and $T$ steps from $0$: $\mathbb E[\tilde M^-_T]\le\frac{aT}{B}+\mathbb E[\tilde X_T]$, where $\tilde M^-_T=\tilde X^-_T$ counts the rounds blocked by the left boundary.
--
--   Differences from the source:
--   - generalization: the walk of Lemma D.7, with step probability ᾱ = (α_B + α_S)/2 from an LPIID solution → every step probability a ∈ [0, 1/2], capacity B ≥ 1 and horizon T; reason: ᾱ ∈ [0, 1/2], so the source lemma is the case a = ᾱ; the proof (drifts of X̃ and X̃²) uses nothing else
--   - encoding: independent ξ̃_t with Pr[±1] = ᾱ; M̃^-_T (Lemma D.8) = X̃^-_T (Lemma D.7) → lazyStep from i.i.d. uniform draws; lazyLeftBlocks; reason: same law; the two names denote one count
--   - encoding: expectations E[·] of the random quantities of the statement → the conclusion also asserts that these quantities are integrable; reason: guards against the Bochner junk value 0; they are bounded functions of finitely many coordinates, so the conclusion only gets stronger
-- source:
--   arXiv:2607.01516v1, Lemma D.8, p. 35 (PDF 35)

import Mathlib
import Definitions.hex_66.hex_7f.Def_AsymTradingProphets_LargeCap
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma D.8 (arXiv:2607.01516v1, p. 35). For the lazy walk `X̃` of Lemma D.7 (step parameter
`a ∈ [0, 1/2]`, capacity `B ≥ 1`, `T` steps from `0`), `E[M̃^-_T] ≤ a T / B + E[X̃_T]`, where
`M̃^-_T = X̃^-_T` counts the rounds blocked by the left boundary. -/
theorem lemma_D_8 (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (T B : ℕ) (hB : 1 ≤ B) :
    Integrable (fun ω => (lazyLeftBlocks a T B ω : ℝ)) volume ∧
    Integrable (fun ω => (lazyWalk a T B T ω : ℝ)) volume ∧
    ∫ ω, (lazyLeftBlocks a T B ω : ℝ) ∂volume ≤
      a * T / B + ∫ ω, (lazyWalk a T B T ω : ℝ) ∂volume := by sorry

end AsymTradingProphets
