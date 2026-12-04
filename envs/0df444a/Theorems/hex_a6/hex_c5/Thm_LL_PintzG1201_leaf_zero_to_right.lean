-- Prove2me | Theorems.hex_a6.hex_c5.Thm_LL_PintzG1201_leaf_zero_to_right
-- name    : LL_PintzG1201.leaf_zero_to_right
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T08:57:27.462758+00:00
-- url     : https://prove2.me/theorems/a6c54318-3ae9-5fe1-9bf9-8dbdd1fb1637
-- title:
--   Moving right of the imaginary axis raises the normalized real part of $G$
-- statement:
--   For real $a, t$ with $0 \le a \le 13$ and $\pi/2 < |t| < 8$, $\dfrac{\operatorname{Re} G(it)}{G(0)} \le \dfrac{\operatorname{Re} G(a+it)}{G(a)}$, where $G(z) = \int_0^2 e^{-zu} g(u)\,du$ and $g(u) = (2-u)^3(4+6u+u^2)/30$.
-- source:
--   J. Pintz, arXiv:1804.09084v2, Lemma 5, display (6.25), page 29, https://arxiv.org/abs/1804.09084

import Mathlib
import Definitions.hex_62.hex_65.Def_LL_PintzG1201_gP
import Definitions.hex_1d.hex_57.Def_LL_PintzG1201_Gc
import Definitions.hex_0e.hex_43.Def_LL_PintzG1201_GR

namespace LL_PintzG1201
theorem leaf_zero_to_right (a t : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 13)
    (ht1 : Real.pi / 2 < |t|) (ht8 : |t| < 8) :
    (Gc (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re / GR 0 ≤
      (Gc ((a : ℂ) + (t : ℂ) * Complex.I)).re / GR a := by sorry
end LL_PintzG1201
