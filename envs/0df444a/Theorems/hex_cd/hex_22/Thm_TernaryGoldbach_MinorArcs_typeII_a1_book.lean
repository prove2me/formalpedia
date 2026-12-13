-- Prove2me | Theorems.hex_cd.hex_22.Thm_TernaryGoldbach_MinorArcs_typeII_a1_book
-- name    : TernaryGoldbach.MinorArcs.typeII_a1_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T15:51:34.969871+00:00
-- url     : https://prove2.me/theorems/cd22e382-3d76-5a35-a90e-da9c5bb304c8
-- title:
--   Type II main bound, a1 subcase (book node)
-- statement:
--   Core Type II main bound for the a1 subcase. For $T \ge 6\cdot 10^6$ with
--   $2\alpha = a/q + \delta/T^3 + k$ (mod 1), $q \le T^2/349$, $|\delta/T^3| \le 1/(q Q_2(T))$,
--   $T/6 < q$, and $16q \le T^3/U_2(T)$, the Type II exponential sum satisfies
--   $$\|S_{II}\| \le \bigl(\sqrt{12\,F_0(L)\,X_0(L)\,B_0(L)} + \mathrm{SEC}(L)\bigr)\,T^{5/2},\qquad L=\log T.$$
--   This is the a1 case of the Type II estimate (main analytic bound, before the numeric inequality).
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Definitions.hex_3d.hex_61.Def_TG2_Circle
import Definitions.hex_2a.hex_6d.Def_TG29b
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs
theorem typeII_a1_book {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : T / 6 < q) (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * a1X0 (Real.log T) * a1B0 (Real.log T)) + a1SEC (Real.log T)) * (T ^ 2 * √T) := by sorry
end TernaryGoldbach.MinorArcs
