-- Prove2me | Theorems.hex_b2.hex_25.Thm_ThermalShadow_corollary_2
-- name    : ThermalShadow.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:56.075374+00:00
-- url     : https://prove2.me/theorems/b2259794-b421-5c4a-8ce4-310935f51b2b
-- title:
--   Corollary 2 — $|S_k|\le1/w$, and $r\ge(3.9+2\varepsilon)\ln(2/\delta)/\varepsilon^2$ independent block means concentrate within $\varepsilon$
-- statement:
--   Let $w\in(0,1]$ and, for each $i\in[r]$, let $X^{(i)}_0,X^{(i)}_1,\dots$ satisfy the hypotheses of Lemma 4, all on one probability space. Let $k\ge1$ and $S^{(i)}_k=(X^{(i)}_0+\dots+X^{(i)}_{k-1})/k$.
--
--   1. $|S^{(i)}_k|\le1/w$ almost surely.
--   2. Let $\varepsilon,\delta\in(0,\tfrac12)$ and $k\ge2/w$, and let $S^{(1)}_k,\dots,S^{(r)}_k$ be mutually independent. If $r\ge(3.9+2\varepsilon)\ln(2/\delta)/\varepsilon^2$, then $O_r=(S^{(1)}_k+\dots+S^{(r)}_k)/r$ satisfies $\Pr[|O_r-\mathbb E[O_r]|>\varepsilon]\le\delta$.
--
--   Differences from the source:
--   - encoding: random variables, mutual independence, Pr[·] → measurable functions on a probability space, iIndepFun of the block means, the measure of the event bounded by ofReal δ; reason: Lean convention; same instances
--   - encoding: i ∈ [r] = {1, …, r} → i : Fin r = {0, …, r−1}; reason: index shift; same family
--   - encoding: the sample mean S_k with k unspecified in clause 1 → k : ℕ with 1 ≤ k (clause 2 has k ≥ 2/w ≥ 2); reason: S_k is undefined at k = 0
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Corollary 2, p. 17

import Mathlib
import Definitions.hex_b4.hex_1a.Def_ThermalShadow_PastSigma

/-!
# Corollary 2 — concentration of independent block means

Chen, Gilyén, arXiv:2603.16845v2, Corollary 2, pp. 17–18.

For each `i ∈ [r]` (0-indexed), `X^{(i)}_0, X^{(i)}_1, …` satisfies the hypotheses of Lemma 4:
values in `{−1/w, 0, 1/w}`, and `Pr[X^{(i)}_j ≠ 0 | X^{(i)}_0, …, X^{(i)}_{j−1}] ≤ (2/√3) w` a.s.
All the sequences live on one probability space. `S^{(i)}_k = (X^{(i)}_0 + ⋯ + X^{(i)}_{k−1})/k`.

1. `|S^{(i)}_k| ≤ 1/w` almost surely.
2. Let `ε, δ ∈ (0, ½)`, `k ≥ 2/w`, `r ≥ (3.9 + 2ε) ln(2/δ)/ε²`, and let `S^{(1)}_k, …, S^{(r)}_k` be
   mutually independent. Then `O_r = (S^{(1)}_k + ⋯ + S^{(r)}_k)/r` satisfies
   `Pr[|O_r − E[O_r]| > ε] ≤ δ`.
-/

namespace ThermalShadow

open MeasureTheory ProbabilityTheory

/-- **Corollary 2** (arXiv:2603.16845v2, pp. 17–18). -/
theorem corollary_2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (r : ℕ) (X : Fin r → ℕ → Ω → ℝ)
    (hXm : ∀ i j, Measurable (X i j))
    (hXv : ∀ i j ω, X i j ω = -1 / w ∨ X i j ω = 0 ∨ X i j ω = 1 / w)
    (hcond : ∀ i j, μ[(fun ω => if X i j ω ≠ 0 then (1 : ℝ) else 0) | pastSigma (X i) j]
      ≤ᵐ[μ] fun _ => 2 / Real.sqrt 3 * w)
    (k : ℕ) (hk : 1 ≤ k) :
    (∀ i, ∀ᵐ ω ∂μ, |(∑ j ∈ Finset.range k, X i j ω) / k| ≤ 1 / w) ∧
    ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 → 2 / w ≤ k →
      (3.9 + 2 * ε) * Real.log (2 / δ) / ε ^ 2 ≤ r →
      iIndepFun (fun i ω => (∑ j ∈ Finset.range k, X i j ω) / k) μ →
      μ {ω | ε < |(∑ i, (∑ j ∈ Finset.range k, X i j ω) / k) / r -
          ∫ ω', (∑ i, (∑ j ∈ Finset.range k, X i j ω') / k) / r ∂μ|} ≤ ENNReal.ofReal δ := by sorry

end ThermalShadow
