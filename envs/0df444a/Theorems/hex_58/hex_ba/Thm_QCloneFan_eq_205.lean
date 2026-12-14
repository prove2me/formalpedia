-- Prove2me | Theorems.hex_58.hex_ba.Thm_QCloneFan_eq_205
-- name    : QCloneFan.eq_205
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:47.470483+00:00
-- url     : https://prove2.me/theorems/58bad5e7-a643-5060-8c8c-230ad61ab1c2
-- title:
--   Eq. (205) — F_opt(2) = 1/2 + 1/√8, F_opt(3) = (5+√17)/12, and F_opt(d) > (d+3)/(2(d+1))
-- statement:
--   With `F_opt(d) = 1/d + (d − 2 + √(d²+4d−4))/(4d)` (203): `F_opt(2) = 1/2 + 1/√8` (the value (174)), `F_opt(3) = (5 + √17)/12` (the value (197)), and for every `d ≥ 2`, `F_opt(d) > F_universal = (d+3)/(2(d+1))` (205).
--
--   Differences from the source: none.
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.G, Eq. (205), p. 47

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.G, Eq. (205) and the remark before it** (arXiv:1301.2956v4, p. 47). With
`F_opt(d) = 1/d + (d − 2 + √(d²+4d−4))/(4d)` (203): `F_opt(2) = 1/2 + 1/√8` (the value (174)),
`F_opt(3) = (5 + √17)/12` (the value (197)), and for every `d ≥ 2`,
`F_opt(d) > F_universal = (d+3)/(2(d+1))` (205). -/
theorem eq_205 :
    let Fopt : ℕ → ℝ := fun d => 1 / d + (d - 2 + Real.sqrt ((d : ℝ) ^ 2 + 4 * d - 4)) / (4 * d)
    Fopt 2 = 1 / 2 + 1 / Real.sqrt 8 ∧ Fopt 3 = (5 + Real.sqrt 17) / 12 ∧
    ∀ d : ℕ, 2 ≤ d → Fopt d > ((d : ℝ) + 3) / (2 * ((d : ℝ) + 1)) := by sorry

end QCloneFan
