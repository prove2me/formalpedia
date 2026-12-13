-- Prove2me | Theorems.hex_b6.hex_a3.Thm_TernaryGoldbach_MinorArcs_typeII_a2_book
-- name    : TernaryGoldbach.MinorArcs.typeII_a2_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T15:32:25.785506+00:00
-- url     : https://prove2.me/theorems/b6a3ac05-b472-5a38-a184-cc0e9a462b56
-- title:
--   Type II main bound, a2 subcase (book node)
-- statement:
--   Core Type II main bound for the a2 subcase. For $T \ge 6\cdot 10^6$ with
--   $2\alpha = a/q + \delta/T^3 + k$ (mod 1), $q \le T^2/349$, $|\delta/T^3| \le 1/(q Q_2(T))$,
--   and $T^3/U_2(T) < 16q$, the Type II exponential sum satisfies
--   $$\left\|\sum_{V_2(T)<p\le U_2(T)} (\log p)\, e(\alpha p)\right\| \le
--   1.413\,(\log T\sqrt{\log T})\,(T^2\sqrt{T}).$$
--   This is the a2 case of the Type II estimate.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Definitions.hex_3d.hex_61.Def_TG2_Circle
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs
theorem typeII_a2_book {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq16 : T ^ 3 / U2 T < 16 * (q : ℝ)) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      1.413 * (Real.log T * √(Real.log T)) * (T ^ 2 * √T) := by sorry
end TernaryGoldbach.MinorArcs
