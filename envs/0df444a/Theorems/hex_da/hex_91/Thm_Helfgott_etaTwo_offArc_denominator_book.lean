-- Prove2me | Theorems.hex_da.hex_91.Thm_Helfgott_etaTwo_offArc_denominator_book
-- name    : Helfgott.etaTwo_offArc_denominator_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T01:28:10.019379+00:00
-- url     : https://prove2.me/theorems/da9107a3-a63f-5869-bae0-1900547abd9c
-- title:
--   Off the major arcs: $n\le\max(1,|\delta|/8)\,q$
-- statement:
--   ## The off-arc denominator bound
--
--   Let $y>0$, $n\in\mathbb N$, $q\ge1$, $(a,q)=1$, and suppose
--   $$2\alpha\equiv \frac aq+\frac{\delta}{y}\pmod 1,\qquad \alpha\notin\mathfrak M_{8,n}(y),$$
--   where $\mathfrak M_{8,n}(y)$ is the parity-dependent major arcs (`majorArcs 8 n y`). Then
--   $$n\;\le\;\max\Bigl(1,\frac{|\delta|}{8}\Bigr)\,q.$$
--
--   Equivalently, off the major arcs the Helfgott parameter $r_\alpha=\max(1,|\delta|/8)q$ dominates the level $n$. This is the contrapositive of "an approximation with $q\le r$ and $|\delta|q<8r$ puts $\alpha$ in $\mathfrak M_{8,r}$".
--
--   **Role.** Converts $\alpha\notin\mathfrak M_{8,n}(y)$ into a lower bound for $r_\alpha$, enabling monotonicity of $g$ to replace $r_\alpha$ by $\min(1,w)n$.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/OffArcs.lean` theorems `mem_majorArcs_of_approx` and `le_rAlpha_of_not_mem` (transported to the `AddCircle` major-arc normalisation).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/OffArcs.lean mem_majorArcs_of_approx, le_rAlpha_of_not_mem

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_offArc_denominator_book (n : ℕ) (y δ : ℝ) (a : ℤ) (q : ℕ)
    (α : AddCircle (1 : ℝ)) (hy : 0 < y) (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / y : ℝ) : AddCircle (1 : ℝ)))
    (hα : α ∉ majorArcs 8 n y) :
    (n : ℝ) ≤ max 1 (|δ| / 8) * (q : ℝ) := by sorry

end Helfgott
