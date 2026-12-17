-- Prove2me | Theorems.hex_ab.hex_25.Thm_OrderTrotter_fact_3
-- name    : OrderTrotter.fact_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:25.254159+00:00
-- url     : https://prove2.me/theorems/ab259922-8c7f-5e0b-a181-8c266ea6d084
-- title:
--   Fact 3 (with Fact 2): the four values of $f_4(c')$ by the position of $01$-substrings
-- statement:
--   For $c'=c'_1c'_2c'_3c'_4\in\{0,1\}^4$, to the printed four significant digits,
--   $$f_4(c')=\begin{cases}-0.0009297&\text{if }c'\text{ contains no }01\text{ substring},\\-0.0003951&\text{if exactly one of }c'_1c'_2,\ c'_3c'_4\text{ is }01,\\0.002650&\text{if }c'_2c'_3=01,\\-0.004509&\text{if }c'=0101.\end{cases}$$
--   The cases are exhaustive, so $f_4$ takes only these four values (Fact 2).
--
--   Differences from the source:
--   - reading: values 'with precision up to 4 significant digits' → |f_4(c′) − v| ≤ 5·10^{−8} for v = −0.0009297, −0.0003951 and ≤ 5·10^{−7} for v = 0.002650, −0.004509; reason: half a unit in the last printed digit: the printed v is the correct rounding
--   - encoding: f_p(c′) := β_{p,c,j}, the coefficient of [H_j,[…,[H_{j+p−1},H_{j+p}]]] in Ã^ND_{p,c} / (−(−i)^{p+1}τ^{p+1}) (A4) → fP p c′: the coefficient of the word X_1⋯X_{p+1} in the τ^{p+1} part of e^{−iτΣX} − S^(p)_{c′}(τ) over noncommuting X, divided by −(−i)^{p+1}, computed in the path representation Y_i = E_{i−1,i} ∈ Mat_{p+2}(ℝ); reason: the matrix coefficient β is not determined when the canonical commutator vanishes; the formal coefficient is the paper's β whenever it is determined and reproduces Facts 1 and 3
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Fact 3 (with Fact 2), p. 24

import Mathlib
import Definitions.hex_a4.hex_c8.Def_OrderTrotter_Coefficient

set_option autoImplicit false

namespace OrderTrotter

/-- Fact 3 (with Fact 2) (arXiv:2610.03672v1, Appendix A, p. 24). For `c' = c'_1c'_2c'_3c'_4 ∈
{0,1}^4` (`false` = 0, `true` = 1), `f_4(c')` is, to the printed 4 significant digits (within half
a unit in the last printed digit):
`−0.0009297` if `c'` contains no `01` substring;
`−0.0003951` if exactly one of `c'_1c'_2`, `c'_3c'_4` is `01`;
`0.002650` if `c'_2c'_3 = 01`;
`−0.004509` if `c' = 0101`.
These cases are exhaustive, so `f_4` takes only these four values (Fact 2). -/
theorem fact_3 (c' : Fin 4 → Bool) :
    ((¬ (c' 0 = false ∧ c' 1 = true) ∧ ¬ (c' 1 = false ∧ c' 2 = true) ∧
        ¬ (c' 2 = false ∧ c' 3 = true)) →
      |fP 4 c' - (-0.0009297)| ≤ 5e-8) ∧
    (((c' 0 = false ∧ c' 1 = true) ∧ ¬ (c' 2 = false ∧ c' 3 = true) ∨
        ¬ (c' 0 = false ∧ c' 1 = true) ∧ (c' 2 = false ∧ c' 3 = true)) →
      |fP 4 c' - (-0.0003951)| ≤ 5e-8) ∧
    ((c' 1 = false ∧ c' 2 = true) → |fP 4 c' - 0.002650| ≤ 5e-7) ∧
    (c' = ![false, true, false, true] → |fP 4 c' - (-0.004509)| ≤ 5e-7) := by sorry

end OrderTrotter
