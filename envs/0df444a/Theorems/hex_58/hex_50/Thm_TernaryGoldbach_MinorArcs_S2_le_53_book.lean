-- Prove2me | Theorems.hex_58.hex_50.Thm_TernaryGoldbach_MinorArcs_S2_le_53_book
-- name    : TernaryGoldbach.MinorArcs.S2_le_53_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T00:48:57.839475+00:00
-- url     : https://prove2.me/theorems/585019fc-fea3-5001-8bc8-1942f615b8e1
-- title:
--   S2 large sieve bound (Helfgott 5.53), G53 shape
-- statement:
--   ## Level-2 analytic input for the a2 case (Helfgott (5.53))
--
--   For $1\le q$, $|2\alpha-a/q-k|\le1/(qQ)$, $0<\rho\le1$, $q\le\rho Q$, $x>0$, and $0<V\le W$, the Type II prime sum $S_2$ on the interval with parameters $U'=\max(U,x/(2W))$, $W'=\max(V,W/2)$ satisfies
--   $$S_2\le\Big(\frac{2(\max(1,2\rho)x^2/(16q)+qx)}{x}+\frac{\max(1,2\rho)x}{2W}+\frac W2\Big)\,\log^2\!\big(\max(V,W/2),W\big).$$
--
--   This is the pointwise large-sieve/Montgomery input used by `typeII_top` for (6.39). Source: calr3/ternary-goldbach `MinorArcs/TypeIITotalGen.lean`, `S2_le_53`.
-- source:
--   calr3/ternary-goldbach, TypeIITotalGen.lean, S2_le_53 (Helfgott 5.53)

import Mathlib
import Definitions.hex_b0.hex_5b.Def_TG27
import Definitions.hex_cb.hex_f2.Def_TG21
import Definitions.hex_3d.hex_61.Def_TG2_Circle
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

theorem S2_le_53_book {α x Q ρ : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hqρ : (q : ℝ) ≤ ρ * Q)
    (hx : 0 < x) {U V : ℕ} {W : ℝ} (hV : 0 < (V : ℝ)) (hVW : (V : ℝ) ≤ W) :
    S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (2 * (max 1 (2 * ρ) * x ^ 2 / (16 * q) + q * x) / x + max 1 (2 * ρ) * x / (2 * W) + W / 2) *
        logSqSum (max V (W / 2)) W := by sorry

end TernaryGoldbach.MinorArcs
