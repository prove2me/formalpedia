-- Prove2me | Theorems.hex_bd.hex_6c.Thm_ShortPathDequant_proposition_3_4
-- name    : ShortPathDequant.proposition_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:56.015647+00:00
-- url     : https://prove2.me/theorems/bd6c1256-228a-5335-8821-a430ededf4fe
-- title:
--   Local-Lipschitz bound on light coordinates
-- statement:
--   Let a weighted MAX-$k$-CSP instance have optimum $x^*$. For every integer $r\ge0$ and every $x\in B_{\mathrm{light}}(x^*,r)$,
--   $$H(x)\ \le\ H_{\min}+2\Lambda_{\max}d_{\mathrm{avg}}\,r.$$
--
--   Flipping a few light coordinates of an optimum costs little. With $r=r^{\mathrm{lip}}_\eta$ this places the restricted ball inside $T_\eta$.
--
--   Differences from the source:
--   - encoding: Λ_max = max_j Λ_j → the real supremum over the constraints, equal to the maximum for m ≥ 1 and 0 when m = 0; reason: the paper leaves the empty maximum undefined; for m = 0 both sides are 0 and the statement holds
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Proposition 3.4, p. 17 (PDF 19)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Proposition 3.4** (Local-Lipschitz bound on light coordinates), arXiv:2604.12131v1,
p. 17 (PDF 19).

For a weighted MAX-k-CSP instance with optimum `x*`, every integer `r ≥ 0` and every
`x ∈ B_light(x*, r)`: `H(x) ≤ H_min + 2 Λ_max d_avg r`. -/
theorem proposition_3_4 {n k : ℕ} (I : WCSP n k) (xstar : Cube n) (hxstar : I.H xstar = Hmin I.H)
    (r : ℕ) (x : Cube n) (hx : x ∈ restrictedBall I.light xstar r) :
    I.H x ≤ Hmin I.H + 2 * I.LambdaMax * I.davg * r := by sorry

end ShortPathDequant
