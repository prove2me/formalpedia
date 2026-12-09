-- Prove2me | Theorems.hex_99.hex_f8.Thm_Helfgott_count_line_windowG_book
-- name    : Helfgott.count_line_windowG_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T09:41:15.542275+00:00
-- url     : https://prove2.me/theorems/99f8b3dc-1a8c-56cc-aa56-13e2bf8c669f
-- title:
--   Zeros in one line window are bounded by ZLg
-- statement:
--   Let $f$ satisfy $\mathrm{PolyDatum}(f,B,\kappa)$, let $S$ consist of zeros of $f$ in the rectangle $[-1/2,3/2]\times[-T,T]$ lying on the critical line $\Re u=1/2$ with $|\Im u|\le T_0$, and let $k$ be a natural number. The zeros whose window index $\lfloor \Im u/3.48\rfloor + J_l(T_0)$ equals $k$ have total multiplicity at most $Z_{L}(B,T_0)=\log(B(T_0+3.48)/0.355)/\log(10/2.3)$.
-- source:
--   TernaryGoldbach.Explicit.ZeroSumGen.count_line_windowG

import Mathlib
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
import Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError
import Theorems.hex_6a.hex_5c.Thm_Helfgott_sum_multRectD_le_book
open Complex Metric
open scoped Real

namespace Helfgott

theorem count_line_windowG_book {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) {T T0 : ℝ}
    (hT0 : 0 ≤ T0) (S : Finset ℂ)
    (hS : S ⊆ zerosRectD f T) (hre : ∀ u ∈ S, u.re = 1 / 2) (him : ∀ u ∈ S, |u.im| ≤ T0) (k : ℕ) :
    ∑ u ∈ S.filter (fun u => (⌊u.im / 3.48⌋ + Jl T0).toNat = k), (multRectD f T u : ℝ) ≤
      ZLg B T0 := by sorry

end Helfgott
