-- Prove2me | Theorems.hex_96.hex_16.Thm_RGGThreshold_rbc_sph_tail
-- name    : RGGThreshold.rbc_sph_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:27:22.947539+00:00
-- url     : https://prove2.me/theorems/96160638-8882-503c-acae-673fe964f630
-- title:
--   Gaussian tail for the first coordinate of a uniform point of $S^{m-1}$
-- statement:
--   Let $m\ge3$ and $0<x<1$. If $y$ is uniform on $S^{m-1}\subset\mathbb R^m$, then
--
--   $$\Pr\big[|y_1|\ge x\big]\le\frac{2\,e^{-(m-1)x^2/2}}{\sqrt{m-1}\;x}.$$
--
--   This is the truncation estimate behind the event $T_s$ of Definition 2.4.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480, §4.2 and proof of Lemma 2.5 (§A.2)

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB

open MeasureTheory

namespace RGGThreshold

theorem rbc_sph_tail (m : ℕ) (hm : 3 ≤ m) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (sphMarg m).real {t | x ≤ |t|} ≤
      2 * Real.exp (-(((m : ℝ) - 1) * x ^ 2 / 2)) / (Real.sqrt ((m : ℝ) - 1) * x) := by sorry

end RGGThreshold
