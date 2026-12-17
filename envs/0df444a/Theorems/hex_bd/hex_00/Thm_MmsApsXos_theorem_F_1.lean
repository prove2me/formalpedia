-- Prove2me | Theorems.hex_bd.hex_00.Thm_MmsApsXos_theorem_F_1
-- name    : MmsApsXos.theorem_F_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:15.273578+00:00
-- url     : https://prove2.me/theorems/bd006d41-b2a3-5615-bd0b-8ed3599d1e3b
-- title:
--   γ_n^{n0}(1−δ,ε) − ε ≥ α + x for large n, α ∈ [3/11, ρ) (corrected: ρ < 1/3)
-- statement:
--   Let $\rho<1/3$ satisfy $2(12\rho-3)\ln(3\rho)=(1-3\rho)(3\ln3-4)$ and $\alpha\in[3/11,\rho)$. For any constant $0<x<\rho-\alpha$ and any $\varepsilon,\delta\to0$ as $n\to\infty$ there is $n_x$ such that for all $n\ge n_x$ and all $n_0\le n$, $\gamma^{n_0}_n(1-\delta,\varepsilon)-\varepsilon\ge\alpha+x$ (process of Definition F.1).
--
--   Differences from the source:
--   - correction: ρ satisfying 2(12ρ−3)ln(3ρ) = (1−3ρ)(3 ln 3 − 4) → the same equation together with ρ < 1/3; reason: the equation's second root ρ = 1/3 makes the claim false: for α = 0.3, δ (or x) = 0.01 the process falls below α after about 0.86n steps (n = 10^4, 10^5); the intended root is ρ ≈ 0.2767738 (p. 4, Theorem B.1)
--   - reading: for any ε, δ → 0 as n → ∞ → for all sequences ε(n) > 0 and δ(n) ≥ 0 tending to 0 (the threshold may depend on them); reason: standard reading of the asymptotic quantifier; δ ≥ 0 is the domain β = 1 − δ ≤ 1 of Definitions C.2/C.3
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem F.1, p. 69

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes

namespace MmsApsXos

/-- **Theorem F.1** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem F.1,
p. 69), corrected. Let `ρ` satisfy `2(12ρ − 3) ln(3ρ) = (1 − 3ρ)(3 ln 3 − 4)` with `ρ < 1/3`, and
`α ∈ [3/11, ρ)`. For any constant `0 < x < ρ − α` and any `ε, δ → 0` there is `n_x` such that for
all `n ≥ n_x` and all `n0 ≤ n`, `γ^{n0}_n(1 − δ, ε) − ε ≥ α + x`.

**Formalization Note.** `ε(n) > 0`, `δ(n) ≥ 0` are sequences tending to `0`. The process is
Definition F.1, `gammaF α n (1 − δ n) (ε n) n0`. `ρ < 1/3` excludes the degenerate root
`ρ = 1/3` of the equation, for which the claim fails (`α = 0.3`, `x = 0.01`, `ε = δ = 0`: the
process falls below `α`); the intended root is `ρ ≈ 0.2767738` (p. 4). -/
theorem theorem_F_1 (ρ : ℝ)
    (hρ : 2 * (12 * ρ - 3) * Real.log (3 * ρ) = (1 - 3 * ρ) * (3 * Real.log 3 - 4))
    (hρ3 : ρ < 1 / 3) (α : ℝ) (hα : 3 / 11 ≤ α) (hαρ : α < ρ) (x : ℝ) (hx : 0 < x)
    (hxρ : x < ρ - α) (ε δ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Filter.Tendsto ε Filter.atTop (nhds 0)) (hδ0 : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    ∃ nx : ℕ, ∀ n : ℕ, nx ≤ n → ∀ n0 : ℕ, n0 ≤ n →
      α + x ≤ gammaF α n (1 - δ n) (ε n) n0 - ε n := by sorry

end MmsApsXos
