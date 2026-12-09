-- Prove2me | Theorems.hex_90.hex_a4.Thm_Helfgott_majorArcs_mem_of_approx_book
-- name    : Helfgott.majorArcs_mem_of_approx_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T01:58:16.542202+00:00
-- url     : https://prove2.me/theorems/90a43acc-1898-5200-a110-616db287211d
-- title:
--   Membership in the major arcs from a Dirichlet approximation, with the parity bookkeeping
-- statement:
--   If $2\alpha \equiv a/q+\delta/y \pmod 1$ with $(a,q)=1$, $q\le r$ and $|\delta|\,q<\delta_0 r$, then $\alpha$ lies in the major arcs $\mathfrak{M}_{\delta_0,r}$ at scale $y$ (`majorArcs δ₀ r y`, Helfgott eq. (3.5)). This is the parity bookkeeping of the arcs: writing $\alpha = m/(2q)+\delta/(2y)$ with $m=a+kq$, if $q$ is odd and $m$ even one uses the odd denominator $q$ with radius $\delta_0 r/(2qy)$ (half of $m$ is the numerator); otherwise $m/(2q)$ is reduced over the even denominator $2q\le 2r$ with radius $\delta_0 r/(qy)$. Counterpart of `mem_majorArcs_of_approx` in MinorArcs/OffArcs.lean.
-- source:
--   Helfgott, The ternary Goldbach conjecture is true, eq. (3.5) and (10.5); repo calr3/ternary-goldbach MinorArcs/OffArcs.lean (mem_majorArcs_of_approx)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem majorArcs_mem_of_approx_book {α : AddCircle (1 : ℝ)} {y δ δ₀ : ℝ} {r : ℕ} {a : ℤ} {q : ℕ}
    (hy : 0 < y) (hδ₀ : 0 ≤ δ₀) (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / y : ℝ) : AddCircle (1 : ℝ)))
    (hqr : (q : ℝ) ≤ (r : ℝ)) (hδq : |δ| * (q : ℝ) < δ₀ * (r : ℝ)) :
    α ∈ majorArcs δ₀ r y := by sorry

end Helfgott
