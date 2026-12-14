-- Prove2me | Theorems.hex_bf.hex_d7.Thm_QCloneFan_eq_203
-- name    : QCloneFan.eq_203
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:07.005551+00:00
-- url     : https://prove2.me/theorems/bfd76744-829c-5f16-85e2-e262c31135c0
-- title:
--   Eqs. (203)-(204) — maximum of (202): 1/d + (d − 2 + √(d²+4d−4))/(4d), attained at (204)
-- statement:
--   For `d ≥ 2`, the maximum of the fidelity (202) `F(α, β) = 1/d + αβ√(2(d−1))/d + β²(d−2)/(2d)` over real `α² + β² = 1` is (203) `F_opt = 1/d + (d − 2 + √(d² + 4d − 4))/(4d)`, attained at (204) `α = (1/2 − (d−2)/(2√(d²+4d−4)))^{1/2}`, `β = (1/2 + (d−2)/(2√(d²+4d−4)))^{1/2}`.
--
--   Differences from the source:
--   - reading: "the optimal fidelity of 1 to 2 phase-covariant quantum cloning machine" → the maximum of (202) over real α² + β² = 1 (IsGreatest), attained at (204); reason: the optimisation the text performs within the family (199); optimality over all machines is not argued here
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.G, Eqs. (203)-(204), p. 47

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.G, Eqs. (203)-(204)** (arXiv:1301.2956v4, p. 47; Fan et al.). For `d ≥ 2`, the maximum
of the fidelity (202) `F(α, β) = 1/d + αβ√(2(d−1))/d + β²(d−2)/(2d)` over real `α² + β² = 1` is
(203) `F_opt = 1/d + (d − 2 + √(d² + 4d − 4))/(4d)`, attained at (204)
`α = (1/2 − (d−2)/(2√(d²+4d−4)))^{1/2}`, `β = (1/2 + (d−2)/(2√(d²+4d−4)))^{1/2}`. -/
theorem eq_203 (d : ℕ) (hd : 2 ≤ d) :
    let F : ℝ → ℝ → ℝ := fun α β =>
      1 / d + α * β * Real.sqrt (2 * (d - 1)) / d + β ^ 2 * (d - 2) / (2 * d)
    let D : ℝ := Real.sqrt ((d : ℝ) ^ 2 + 4 * d - 4)
    let Fopt : ℝ := 1 / d + (d - 2 + D) / (4 * d)
    let α₀ : ℝ := Real.sqrt (1 / 2 - (d - 2) / (2 * D))
    let β₀ : ℝ := Real.sqrt (1 / 2 + (d - 2) / (2 * D))
    IsGreatest {x | ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ x = F α β} Fopt ∧
    α₀ ^ 2 + β₀ ^ 2 = 1 ∧ F α₀ β₀ = Fopt := by sorry

end QCloneFan
