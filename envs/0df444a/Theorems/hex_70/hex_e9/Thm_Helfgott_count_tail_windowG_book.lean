-- Prove2me | Theorems.hex_70.hex_e9.Thm_Helfgott_count_tail_windowG_book
-- name    : Helfgott.count_tail_windowG_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T09:46:08.839098+00:00
-- url     : https://prove2.me/theorems/70e91bf3-4a7e-55a6-bb5b-66ef9d042d64
-- title:
--   Zeros in one tail window are bounded by 2*Z3g + 2*c3g*(k+1)
-- statement:
--   Let $f$ satisfy $\mathrm{PolyDatum}(f,B,\kappa)$ and let $S$ be zeros of $f$ inside the rectangle $[-1/2,3/2]\times[-T,T]$ with $0<\Re u<1$ and $|\Im u|>T_0$, where $T_0>0$. Then the zeros of $S$ in the $k$-th tail window, i.e. with $\lfloor (|\Im u|-T_0)/4.4\rfloor_+=k$, have total multiplicity at most $2Z_3(B,T_0)+2c_3(\kappa,T_0)(k+1)$, where $Z_3=\log(B(T_0)/0.355)/\log(10/3)$ and $c_3=\kappa\cdot 4.4/T_0/\log(10/3)$.
-- source:
--   TernaryGoldbach.Explicit.ZeroSumGen.count_tail_windowG

import Mathlib
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
import Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError
import Theorems.hex_6a.hex_5c.Thm_Helfgott_sum_multRectD_le_book
open Complex Metric
open scoped Real

namespace Helfgott

theorem count_tail_windowG_book {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) {T T0 : ℝ}
    (hT0 : 0 < T0) (S : Finset ℂ)
    (hS : S ⊆ zerosRectD f T) (hre : ∀ u ∈ S, 0 < u.re ∧ u.re < 1) (him : ∀ u ∈ S, T0 < |u.im|)
    (k : ℕ) :
    ∑ u ∈ S.filter (fun u => ⌊(|u.im| - T0) / 4.4⌋₊ = k), (multRectD f T u : ℝ) ≤
      2 * Z3g B T0 + 2 * c3g κ T0 * (k + 1) := by sorry

end Helfgott
