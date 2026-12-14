-- Prove2me | Theorems.hex_8f.hex_e6.Thm_QCloneFan_eq_230
-- name    : QCloneFan.eq_230
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:26.680491+00:00
-- url     : https://prove2.me/theorems/8fe60340-e102-5260-b6bb-caba3c21ed95
-- title:
--   Eqs. (228)-(230) — all d + 1 MUBs: F = 1 − d(d−1)x², F_E = 1 − d(d−1)x′²
-- statement:
--   For prime `d` and real `v, x` with the normalization of (219) at `y = x`, `v² + (d²−1)x² = 1`: Bob's fidelity is (228) `F = v² + (d−1)x² = 1 − d(d−1)x²`; the parameters (226) at `y = x` are (230) `x′ = y′ = (v − x)/d`, `v′ = [v + (d²−1)x]/d`; and Eve's fidelity is (229) `F_E = v′² + (d−1)x′² = 1 − d(d−1)x′²`.
--
--   Differences from the source: none.
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.I, Eqs. (228)-(230), p. 50

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.I, Eqs. (228)-(230)** (arXiv:1301.2956v4, p. 50; all `d + 1` MUBs). For prime `d` and
real `v, x` with the normalization of (219) at `y = x`, `v² + (d²−1)x² = 1`: Bob's fidelity is
(228) `F = v² + (d−1)x² = 1 − d(d−1)x²`; the parameters (226) at `y = x` are (230)
`x′ = y′ = (v − x)/d`, `v′ = [v + (d²−1)x]/d`; and Eve's fidelity is (229)
`F_E = v′² + (d−1)x′² = 1 − d(d−1)x′²`. -/
theorem eq_230 (d : ℕ) (hd : d.Prime) (v x : ℝ) (h : v ^ 2 + ((d : ℝ) ^ 2 - 1) * x ^ 2 = 1) :
    let xp : ℝ := (v + (d - 2) * x + (1 - d) * x) / d
    let yp : ℝ := (v - 2 * x + x) / d
    let vp : ℝ := (v + 2 * (d - 1) * x + (d - 1) ^ 2 * x) / d
    v ^ 2 + (d - 1) * x ^ 2 = 1 - d * (d - 1) * x ^ 2 ∧
    xp = (v - x) / d ∧ yp = (v - x) / d ∧ vp = (v + ((d : ℝ) ^ 2 - 1) * x) / d ∧
    vp ^ 2 + (d - 1) * xp ^ 2 = 1 - d * (d - 1) * xp ^ 2 := by sorry

end QCloneFan
