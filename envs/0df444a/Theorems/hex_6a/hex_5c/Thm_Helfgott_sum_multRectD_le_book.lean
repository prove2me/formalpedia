-- Prove2me | Theorems.hex_6a.hex_5c.Thm_Helfgott_sum_multRectD_le_book
-- name    : Helfgott.sum_multRectD_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T09:26:27.382755+00:00
-- url     : https://prove2.me/theorems/6a5c142b-86db-5c17-a5e6-7d6807ff0c77
-- title:
--   Window count: multiplicities of rectangle zeros in a disc around 2+ic are bounded by Jensen
-- statement:
--   Let $f$ satisfy $\mathrm{PolyDatum}(f,B,\kappa)$, let $S$ be a finite set of zeros of $f$ strictly inside the rectangle $[-1/2,3/2]\times[-T,T]$, and let $c,r$ be real with $0<r<10$ and $|u-(2+ic)|\le r$ for every $u\in S$. Then $\sum_{u\in S} m_u\le \log(B(c)/0.355)/\log(10/r)$, where $m_u$ is the multiplicity of $u$.
-- source:
--   TernaryGoldbach.Explicit.ZeroSumGen.sum_multRectD_le

import Mathlib
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
import Theorems.hex_da.hex_be.Thm_Helfgott_divB_eq_of_mem_book
import Theorems.hex_46.hex_9d.Thm_Helfgott_sum_divB_le_finsum_book
import Theorems.hex_de.hex_8b.Thm_Helfgott_PolyDatum_zero_count_book
open Complex Metric
open scoped Real

namespace Helfgott

theorem sum_multRectD_le_book {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) {T : ℝ}
    (S : Finset ℂ) (hS : S ⊆ zerosRectD f T)
    (c : ℝ) {r : ℝ} (hr : 0 < r) (hr10 : r < 10) (hball : ∀ u ∈ S, ‖u - (2 + c * I)‖ ≤ r) :
    ∑ u ∈ S, (multRectD f T u : ℝ) ≤ Real.log (B c / 0.355) / Real.log (10 / r) := by sorry

end Helfgott
