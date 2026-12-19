-- Prove2me | Theorems.hex_7b.hex_da.Thm_PriorAgnosticAgg_lehmer_half_q1
-- name    : PriorAgnosticAgg.lehmer_half_q1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:30:24.101028+00:00
-- url     : https://prove2.me/theorems/7bda005d-95dd-5dce-b778-9dc02e8e17b4
-- title:
--   Lower-envelope certificate for $L_{-1/2}$
-- statement:
--   **Lower-envelope certificate for the Lehmer mean $L_{-1/2}$.** Let
--   $$\varphi(x)=-t+t^2-2t^3,\qquad t=x-\tfrac12 .$$
--   For $a,b\in[0,1]$ let
--   $$L_{-1/2}(a,b)=\frac{ab}{a+b-\sqrt{ab}}\qquad(\text{and }0\text{ at the origin}).$$
--   Then for every $y$ with $L_{-1/2}(a,b)\le y\le1$,
--   $$(1-y)^2\ \le\ \tfrac14+\varphi(a)(1-a)+\varphi(b)(1-b).$$
--
--   This is the "$q=1$" half of a multiplier certificate for general-minimax aggregation (Section 4.2, minimax value $\tfrac14$). Any aggregator lying above the Lehmer mean $L_{-1/2}$ satisfies the high-state inequality with this multiplier.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
universe u

namespace PriorAgnosticAgg
theorem lehmer_half_q1 (a b y : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hy1 : a * b / (a + b - Real.sqrt (a * b)) ≤ y) (hy2 : y ≤ 1) :
    (1 - y) ^ 2 ≤ 1 / 4 + (-(a - 1 / 2) + (a - 1 / 2) ^ 2 - 2 * (a - 1 / 2) ^ 3) * (1 - a) + (-(b - 1 / 2) + (b - 1 / 2) ^ 2 - 2 * (b - 1 / 2) ^ 3) * (1 - b) := by sorry
end PriorAgnosticAgg
