-- Prove2me | Theorems.hex_81.hex_13.Thm_MmsApsXos_theorem_A_3
-- name    : MmsApsXos.theorem_A_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:02.910863+00:00
-- url     : https://prove2.me/theorems/81137648-42a9-5865-aa94-b9edbe6c5efc
-- title:
--   Limit γ_n^n ≥ α + δ for the α ≥ 3/11 process (corrected: ρ < 1/3)
-- statement:
--   Let $\rho<1/3$ satisfy $2(12\rho-3)\ln(3\rho)=(1-3\rho)(3\ln3-4)$ (so $\rho\approx0.2767738$) and $\alpha\in[3/11,\rho)$. For every $0<\delta<\rho-\alpha$ there is $n_\delta$ such that the process of Lemma A.10 satisfies $\gamma^n_n\ge\alpha+\delta$ for all $n\ge n_\delta$.
--
--   Differences from the source:
--   - correction: ρ satisfying 2(12ρ−3)ln(3ρ) = (1−3ρ)(3 ln 3 − 4) → the same equation together with ρ < 1/3; reason: the equation's second root ρ = 1/3 makes the claim false: for α = 0.3, δ (or x) = 0.01 the process falls below α after about 0.86n steps (n = 10^4, 10^5); the intended root is ρ ≈ 0.2767738 (p. 4, Theorem B.1)
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem A.3, p. 32

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes

namespace MmsApsXos

/-- **Theorem A.3** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem A.3,
p. 32), corrected. Let `ρ` satisfy `2(12ρ − 3) ln(3ρ) = (1 − 3ρ)(3 ln 3 − 4)` with `ρ < 1/3`, and
`α ∈ [3/11, ρ)`. For any constant `0 < δ < ρ − α` there is `n_δ` such that the process of
Lemma A.10 satisfies `γ^n_n ≥ α + δ` for all `n ≥ n_δ`.

**Formalization Note.** The equation has two roots in `(0, 1/3]`: `ρ ≈ 0.2767738` (named on
p. 4 and in Theorem B.1) and the degenerate `ρ = 1/3`, where both sides vanish. For `ρ = 1/3`
the claim fails (e.g. `α = 0.3`, `δ = 0.01`: the process drops below `α` after about `0.86n`
steps for `n = 10^4, 10^5`), so `ρ < 1/3` selects the intended root. `γ^n_n` is
`gammaA10 α n n`. -/
theorem theorem_A_3 (ρ : ℝ)
    (hρ : 2 * (12 * ρ - 3) * Real.log (3 * ρ) = (1 - 3 * ρ) * (3 * Real.log 3 - 4))
    (hρ3 : ρ < 1 / 3) (α : ℝ) (hα : 3 / 11 ≤ α) (hαρ : α < ρ) (δ : ℝ) (hδ : 0 < δ)
    (hδρ : δ < ρ - α) :
    ∃ nδ : ℕ, ∀ n : ℕ, nδ ≤ n → α + δ ≤ gammaA10 α n n := by sorry

end MmsApsXos
