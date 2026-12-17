-- Prove2me | Theorems.hex_cd.hex_c5.Thm_MmsApsXos_theorem_E_1
-- name    : MmsApsXos.theorem_E_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:03.291307+00:00
-- url     : https://prove2.me/theorems/cdc57f27-3765-5733-9659-9171ad7c5683
-- title:
--   γ_n^{n0}(1−δ,ε) − ε ≥ α + x for large n, α ∈ [1/4, 3/11)
-- statement:
--   For $\alpha\in[1/4,3/11)$ let $\rho$ satisfy $2(1-\rho+\alpha\ln\rho)=1-\alpha$. For any constant $0<x<\rho-\alpha$ and any $\varepsilon,\delta\to0$ as $n\to\infty$, there is $n_x$ such that for all $n\ge n_x$ and all $n_0\le n$, $\gamma^{n_0}_n(1-\delta,\varepsilon)-\varepsilon\ge\alpha+x$ (process of Definition E.1).
--
--   Differences from the source:
--   - reading: for any ε, δ → 0 as n → ∞ → for all sequences ε(n) > 0 and δ(n) ≥ 0 tending to 0 (the threshold may depend on them); reason: standard reading of the asymptotic quantifier; δ ≥ 0 is the domain β = 1 − δ ≤ 1 of Definitions C.2/C.3
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem E.1, p. 64

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes

namespace MmsApsXos

/-- **Theorem E.1** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem E.1,
p. 64). For `α ∈ [1/4, 3/11)` let `ρ` satisfy `2(1 − ρ + α ln ρ) = 1 − α`. For any constant
`0 < x < ρ − α` and any `ε, δ → 0` as `n → ∞` there is `n_x` such that for all `n ≥ n_x` and all
`n0 ≤ n`, `γ^{n0}_n(1 − δ, ε) − ε ≥ α + x`.

**Formalization Note.** `ε, δ` are sequences `ε(n) > 0`, `δ(n) ≥ 0` (so `β = 1 − δ ≤ 1`) tending
to `0`; `n_x` may depend on them. `γ^{n0}_n(1−δ, ε)` is `gammaE α n (1 − δ n) (ε n) n0`. -/
theorem theorem_E_1 (α ρ : ℝ) (hα : 1 / 4 ≤ α) (hα' : α < 3 / 11)
    (hρ : 2 * (1 - ρ + α * Real.log ρ) = 1 - α) (x : ℝ) (hx : 0 < x) (hxρ : x < ρ - α)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Filter.Tendsto ε Filter.atTop (nhds 0)) (hδ0 : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    ∃ nx : ℕ, ∀ n : ℕ, nx ≤ n → ∀ n0 : ℕ, n0 ≤ n →
      α + x ≤ gammaE α n (1 - δ n) (ε n) n0 - ε n := by sorry

end MmsApsXos
