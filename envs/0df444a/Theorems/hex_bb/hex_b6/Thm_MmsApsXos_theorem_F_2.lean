-- Prove2me | Theorems.hex_bb.hex_b6.Thm_MmsApsXos_theorem_F_2
-- name    : MmsApsXos.theorem_F_2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:03.291101+00:00
-- url     : https://prove2.me/theorems/bbb64800-57e3-5173-8486-8f3aa1e4b573
-- title:
--   Sufficient condition (10) for γ_n^{n0}(β,ε) ≥ ρ, α ≥ 3/11 (corrected: β ≥ 3α+ε)
-- statement:
--   Let $\varepsilon>0$, $3/11\le\alpha<1/3$, $\alpha+\varepsilon\le\rho<1$, $\beta\ge3\alpha+\varepsilon$ (hence $\beta>\alpha+\varepsilon$), and integers $1\le d\le n$, $n_0\ge1$. If condition (10) of p. 69 holds,
--   $$\tfrac{3(3\alpha-\rho-\alpha\ln(3\alpha)+\alpha\ln\rho)}{4\alpha}+\tfrac{1-3\alpha+(12\alpha-3)\ln(3\alpha)}{2(1-3\alpha)}\ge\tfrac{n_0}n+\varepsilon\bigl(\tfrac1\alpha+\tfrac{1-\ln(3\alpha)}{2(1-3\alpha)}\bigr)+\tfrac{1-\beta+(12\alpha-3)\ln\beta}{2(1-3\alpha)}+\tfrac{d(1-\rho/\beta)}n+\tfrac{3((3\alpha+\varepsilon)/\beta-\rho/\beta+1/d)}{2(\rho/\beta)(\rho d/\beta+1)}+\tfrac{3(1-(3\alpha+\varepsilon)/\beta)}{2((3\alpha+\varepsilon)/\beta)((3\alpha+\varepsilon)d/\beta+1)}+\tfrac{3\beta(\beta/d+4\alpha)}{4(3\alpha+\varepsilon)\alpha d}+\tfrac{\beta-\varepsilon-12\alpha+3}{2d(1-3\alpha)},$$
--   then the process of Definition F.1 satisfies $\gamma^{n_0}_n(\beta,\varepsilon)\ge\rho$.
--
--   Differences from the source:
--   - correction: β > α + ε (Definition F.1), no relation between β and 3α + ε → β ≥ 3α + ε in place of β > α + ε (which it implies); reason: false as printed: α = 3/10, ε = 1/50, β = 9/20, ρ = 449/1000, n = 1000, n0 = 2, d = 100 satisfy (10) (slack ≈ 0.238) while γ^2 = (1 − 4α/(3(β−ε−α)n))β ≈ 0.44862 < ρ; the proof splits the sum at ⌈(3α+ε)d/β⌉ ≤ d (p. 69), i.e. presupposes 3α + ε ≤ β, and Corollary F.1 uses β = 1 − δ; excluded: starts β < 3α + ε
--   - reading: 0 < δ ≤ 1 − (α + ε) (δ does not occur in (10)) → δ dropped; reason: a hypothesis on a variable the statement never uses
--   - encoding: integer d ≤ n; iteration n0 → 1 ≤ d ≤ n and n0 ≥ 1; reason: (10) divides by d; iterations are numbered from 1
--   - reading: α unrestricted in the statement → 3/11 ≤ α < 1/3; reason: the process γ_n^k(β, ε) of the statement is Definition F.1 (p. 68), which assumes 3/11 ≤ α < 1/3
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem F.2, p. 69

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes

namespace MmsApsXos

/-- **Theorem F.2** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem F.2,
p. 69), corrected. For `ε > 0` let `α + ε ≤ ρ < 1`, consider `γ^k_n = γ^k_n(β, ε)`
(Definition F.1, `3/11 ≤ α < 1/3`) with **`β ≥ 3α + ε`** (which gives the domain `β > α + ε`), and an integer
`1 ≤ d ≤ n`. Then `γ^{n0}_n ≥ ρ` if `n, n0, d` satisfy (10):
`3(3α − ρ − α ln(3α) + α ln ρ)/(4α) + (1 − 3α + (12α−3) ln(3α))/(2(1−3α)) ≥ n0/n
 + ε(1/α + (1 − ln(3α))/(2(1−3α))) + (1 − β + (12α−3) ln β)/(2(1−3α)) + d(1 − ρ/β)/n
 + 3((3α+ε)/β − ρ/β + 1/d)/(2(ρ/β)(ρd/β + 1)) + 3(1 − (3α+ε)/β)/(2((3α+ε)/β)((3α+ε)d/β + 1))
 + 3β(β/d + 4α)/(4(3α+ε)αd) + (β − ε − 12α + 3)/(2d(1−3α))`.

**Formalization Note.** The printed hypothesis `0 < δ ≤ 1 − (α+ε)` names a `δ` that does not
occur (the start is `β`) and is dropped; `d ≥ 1` because (10) divides by `d`; iterations count
from `n0 ≥ 1`. Correction: without `β ≥ 3α + ε` the claim is false — `α = 3/10`,
`ε = 1/50`, `β = 9/20`, `ρ = 449/1000`, `n = 1000`, `n0 = 2`, `d = 100` satisfy (10) while
`γ^2_n = (1 − 4α/(3(β−ε−α)n))β ≈ 0.44862 < ρ`. The proof splits the sum at `⌈(3α+ε)d/β⌉ ≤ d`, which
presupposes `3α + ε ≤ β` (p. 69); Corollary F.1 uses `β = 1 − δ`. -/
theorem theorem_F_2 (α ε ρ β : ℝ) (hα : 3 / 11 ≤ α) (hα' : α < 1 / 3) (hε : 0 < ε)
    (hρ1 : α + ε ≤ ρ) (hρ2 : ρ < 1) (hβ3 : 3 * α + ε ≤ β) (n n0 d : ℕ)
    (hn0 : 1 ≤ n0) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (h10 : (n0 : ℝ) / n + ε * (1 / α + (1 - Real.log (3 * α)) / (2 * (1 - 3 * α))) +
        (1 - β + (12 * α - 3) * Real.log β) / (2 * (1 - 3 * α)) + d * (1 - ρ / β) / n +
        3 * ((3 * α + ε) / β - ρ / β + 1 / (d : ℝ)) / (2 * (ρ / β) * (ρ * d / β + 1)) +
        3 * (1 - (3 * α + ε) / β) / (2 * ((3 * α + ε) / β) * ((3 * α + ε) * d / β + 1)) +
        3 * β * (β / d + 4 * α) / (4 * (3 * α + ε) * α * d) +
        (β - ε - 12 * α + 3) / (2 * d * (1 - 3 * α)) ≤
      3 * (3 * α - ρ - α * Real.log (3 * α) + α * Real.log ρ) / (4 * α) +
        (1 - 3 * α + (12 * α - 3) * Real.log (3 * α)) / (2 * (1 - 3 * α))) :
    ρ ≤ gammaF α n β ε n0 := by sorry

end MmsApsXos
