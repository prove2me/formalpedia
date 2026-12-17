-- Prove2me | Theorems.hex_86.hex_c2.Thm_MmsApsXos_theorem_C_3
-- name    : MmsApsXos.theorem_C_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:03.232032+00:00
-- url     : https://prove2.me/theorems/86c23fcf-af17-5f24-abd3-7395a3439e4a
-- title:
--   γ_n^n(1−δ,ε) − ε ≥ α + (ρ−α)/2 for large n, α ∈ [1/4, 3/11)
-- statement:
--   Let $\alpha\in[1/4,3/11)$ and $\rho$ satisfy $2(1-\rho+\alpha\ln\rho)=1-\alpha$. For any $\varepsilon,\delta\to0$ as $n\to\infty$ there is $n_\alpha$ such that for all $n\ge n_\alpha$, $\gamma^n_n(1-\delta,\varepsilon)-\varepsilon\ge\alpha+(\rho-\alpha)/2$ (process of Definition C.2).
--
--   Differences from the source:
--   - reading: for any ε, δ → 0 as n → ∞ → for all sequences ε(n) > 0 and δ(n) ≥ 0 tending to 0 (the threshold may depend on them); reason: standard reading of the asymptotic quantifier; δ ≥ 0 is the domain β = 1 − δ ≤ 1 of Definitions C.2/C.3
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem C.3, p. 47

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes

namespace MmsApsXos

/-- **Theorem C.3** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem C.3,
p. 47). Let `α ∈ [1/4, 3/11)` and `ρ` satisfy `2(1 − ρ + α ln ρ) = 1 − α`. For any `ε, δ → 0` as
`n → ∞` there is `n_α` such that for all `n ≥ n_α`, `γ^n_n(1 − δ, ε) − ε ≥ α + (ρ − α)/2`.

**Formalization Note.** `ε, δ` are sequences `ε(n) > 0`, `δ(n) ≥ 0` (Definition C.2 has
`β = 1 − δ ≤ 1`) tending to `0`; `n_α` may depend on them. The process is Definition C.2,
`gammaE α n (1 − δ n) (ε n) n`. -/
theorem theorem_C_3 (α ρ : ℝ) (hα : 1 / 4 ≤ α) (hα' : α < 3 / 11)
    (hρ : 2 * (1 - ρ + α * Real.log ρ) = 1 - α)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Filter.Tendsto ε Filter.atTop (nhds 0)) (hδ0 : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n → α + (ρ - α) / 2 ≤ gammaE α n (1 - δ n) (ε n) n - ε n := by sorry

end MmsApsXos
