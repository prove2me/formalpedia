-- Prove2me | Theorems.hex_61.hex_08.Thm_LL_PintzG1201_leaf_left_to_zero
-- name    : LL_PintzG1201.leaf_left_to_zero
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T08:57:17.265945+00:00
-- url     : https://prove2.me/theorems/6108e9de-1517-528a-b671-8eaa433dd137
-- title:
--   Moving left of the imaginary axis lowers the normalized real part of $G$
-- statement:
--   For real $b, t$ with $0 \le b \le 5/4$ and $\pi/2 < |t| < 8$, $\dfrac{\operatorname{Re} G(-b+it)}{G(-b)} \le \dfrac{\operatorname{Re} G(it)}{G(0)}$, where $G(z) = \int_0^2 e^{-zu} g(u)\,du$ and $g(u) = (2-u)^3(4+6u+u^2)/30$.
-- source:
--   J. Pintz, arXiv:1804.09084v2, Lemma 5, display (6.25), page 29, https://arxiv.org/abs/1804.09084

import Mathlib
import Definitions.hex_62.hex_65.Def_LL_PintzG1201_gP
import Definitions.hex_1d.hex_57.Def_LL_PintzG1201_Gc
import Definitions.hex_0e.hex_43.Def_LL_PintzG1201_GR

namespace LL_PintzG1201
theorem leaf_left_to_zero (b t : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ 5 / 4)
    (ht1 : Real.pi / 2 < |t|) (ht8 : |t| < 8) :
    (Gc (((-b : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re / GR (-b) ≤
      (Gc (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re / GR 0 := by sorry
end LL_PintzG1201
