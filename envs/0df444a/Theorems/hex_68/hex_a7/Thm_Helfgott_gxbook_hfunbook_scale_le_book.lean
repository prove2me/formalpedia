-- Prove2me | Theorems.hex_68.hex_a7.Thm_Helfgott_gxbook_hfunbook_scale_le_book
-- name    : Helfgott.gxbook_hfunbook_scale_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T16:20:20.207061+00:00
-- url     : https://prove2.me/theorems/68a71945-4a82-5f95-ba17-7695d684ffa6
-- title:
--   Scale transfer for the book level functions g and h
-- statement:
--   Scale transfer for the two branches of the level function. Let $y>0$ with $y\ge e^9$, $w>0$, $n\le y^{1/3}/6$ and $670\le\min(1,w)n$. Then
--   $$g_{wy}(\min(1,w)n)\ \le\ g_y(n)\cdot\max(1,1/w),\qquad h(wy)\ \le\ h(y)\cdot\max(1,1/w),$$
--   with $g$, $h$ the book's closed forms (so both are bounded by the level-$y$ values up to the scale factor $\max(1,1/w)$). This is the inequality that lets a single level-$n$ value $g_y(n)$ control every intermediate scale $wy$ for $w_0\le w\le 1$ in the Mellin average; it reduces to the monotonicity of $F_r$, $L_g$ and $R$ together with elementary power inequalities.
-- source:
--   calr3/ternary-goldbach, MinorArcs/LinftyLevels.lean (gx_scale_le, hfun_scale_le, gx_scale_le_of_le_one, gx_scale_le_of_one_le)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem gxbook_hfunbook_scale_le_book (y n w : ℝ) (hy : 0 < y) (h9 : rexp 9 ≤ y)
    (hw : 0 < w) (hn : 670 ≤ min 1 w * n) (hny : n ≤ y ^ (1 / 3 : ℝ) / 6) :
    gxbook (w * y) (min 1 w * n) ≤ gxbook y n * max 1 (1 / w) ∧
      hfunbook (w * y) ≤ hfunbook y * max 1 (1 / w) := by sorry

end Helfgott
