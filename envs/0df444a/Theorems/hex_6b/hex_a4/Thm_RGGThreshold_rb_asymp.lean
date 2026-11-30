-- Prove2me | Theorems.hex_6b.hex_a4.Thm_RGGThreshold_rb_asymp
-- name    : RGGThreshold.rb_asymp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:46.541161+00:00
-- url     : https://prove2.me/theorems/6ba4a8a8-471a-5bb4-92d0-c26a174027f9
-- title:
--   Error term $nR_{n,d,p}$ is negligible
-- statement:
--   For every $C$, $B$ and $\delta>0$, for all large $n$, all $p$ with $n^{-1/5}(\log n)^{B+1}\le p\le1$ and all $d\ge n^3p^3$,
--
--   $$C(\log n)^B\,n\,R_{n,d,p}\le\delta,\qquad R_{n,d,p}=\frac{n^{3/2}p^{1/2}}{d}+\frac{n^3p^2+n^{5/2}}{d^{3/2}}+\frac{n^4p^2}{d^2}.$$
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §3, p.11

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

theorem rb_asymp (C : ℝ) (B : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ (B + 1) ≤ p → p ≤ 1 →
    ∀ d : ℕ, (n : ℝ) ^ 3 * p ^ 3 ≤ d →
    C * Real.log n ^ B * n * Rerr n d p ≤ δ := by sorry

end RGGThreshold
