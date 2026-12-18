-- Prove2me | Theorems.hex_88.hex_c4.Thm_DoubleDiagonal_theorem_4
-- name    : DoubleDiagonal.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:46.308206+00:00
-- url     : https://prove2.me/theorems/88c42ab2-4501-5021-9583-91ae95ee9cc3
-- title:
--   Theorem 4 — uniqueness and closed form of the critical threshold
-- statement:
--   Under Assumption 2, for every $\alpha_L\in(0,1)$: $a^*(\alpha_L)>0$, $\Psi(a^*(\alpha_L),\alpha_L)=0$, and every $a>0$ with $\Psi(a,\alpha_L)=0$ equals $a^*(\alpha_L)$. (i) For $0<a<a^*(\alpha_L)$: $\Psi>0$, and $|\mathrm{Bias}_{DD}(\varepsilon)|<|\mathrm{Bias}_{TSRN}(\varepsilon)|$ for all sufficiently small $\varepsilon>0$. (ii) For $a>a^*(\alpha_L)$: $\Psi<0$, and $|\mathrm{Bias}_{DD}(\varepsilon)|>|\mathrm{Bias}_{TSRN}(\varepsilon)|$ for all sufficiently small $\varepsilon>0$. Moreover $a^*(\alpha_L)=\dfrac{4(2\alpha_L^2-8\alpha_L+7)+4\sqrt{8\alpha_L^2-24\alpha_L+17}}{2(\alpha_L-2)(\alpha_L-4)}$ (37).
--
--   Differences from the source:
--   - reading: "hence |Bias_DD| < |Bias_TSRN|" (resp. >), with no ε stated → for all sufficiently small ε > 0 (∃ δ > 0, ∀ ε ∈ (0, δ)); reason: §7.4 (p. 13) and the end of §A.9 derive the comparison for sufficiently small ε
--   - encoding: a*(α_L), the unique zero of Ψ(·, α_L) on (0, ∞) → thresholdA α_L, a chosen a > 0 with Ψ(a, α_L) = 0 (Classical.epsilon); reason: Theorem 4 proves the zero exists and is unique, so the choice is the paper's a*(α_L)
--   - encoding: Ψ = ℬ_DD + ℬ_TSRN with ℬ derivatives (Definition 3, §7.4) → Ψ built from derivWithin within ε ≥ 0; reason: derivWithin is the derivative whenever it exists; its existence is asserted in Theorems 2 and 3
--   - encoding: the steady state (asserted unique in §3.3, used in §A.5) → a chosen solution (Classical.epsilon) of the steady-state equations in the physical range; reason: Lean needs one value; it is the paper's steady state whenever that is unique, as the paper asserts
-- source:
--   arXiv:2610.41294v1, Theorem 4, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_19.hex_12.Def_DoubleDiagonal_Threshold

namespace DoubleDiagonal

/-- Theorem 4 (arXiv:2610.41294v1, p. 13).  Under Assumption 2, for each `α_L ∈ (0, 1)` the
threshold `a*(α_L)` is positive, `Ψ(a*(α_L), α_L) = 0`, and it is the only zero of `Ψ(·, α_L)`
on `(0, ∞)`.  (i) For `0 < a < a*(α_L)`: `Ψ > 0`, hence `|Bias_DD(ε)| < |Bias_TSRN(ε)|` for all
sufficiently small `ε > 0`.  (ii) For `a > a*(α_L)`: `Ψ < 0`, hence `|Bias_DD(ε)| > |Bias_TSRN(ε)|`
for all sufficiently small `ε > 0`.  The threshold has the closed form
`a*(α_L) = [4(2α_L² − 8α_L + 7) + 4√(8α_L² − 24α_L + 17)] / [2(α_L − 2)(α_L − 4)]` (37). -/
theorem theorem_4 (αL : ℝ) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    0 < thresholdA αL ∧
    combinedBias (thresholdA αL) αL = 0 ∧
    (∀ a : ℝ, 0 < a → combinedBias a αL = 0 → a = thresholdA αL) ∧
    (∀ a : ℝ, 0 < a → a < thresholdA αL →
      0 < combinedBias a αL ∧
      ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasDD a αL ε| < |biasTSRN a αL ε|) ∧
    (∀ a : ℝ, thresholdA αL < a →
      combinedBias a αL < 0 ∧
      ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, |biasTSRN a αL ε| < |biasDD a αL ε|) ∧
    thresholdA αL =
      (4 * (2 * αL ^ 2 - 8 * αL + 7) + 4 * Real.sqrt (8 * αL ^ 2 - 24 * αL + 17)) /
        (2 * (αL - 2) * (αL - 4)) := by sorry

end DoubleDiagonal
