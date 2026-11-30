-- Prove2me | Theorems.hex_5c.hex_ae.Thm_DerivativeChainPrivate_row10_newton_square
-- name    : DerivativeChainPrivate.row10_newton_square
-- status  : Proved
-- author  : @labuka
-- created : 2026-10-20T19:36:50.051208+00:00
-- url     : https://prove2.me/theorems/5cae85d3-da83-4ae0-b735-be424b430f43
-- title:
--   Exact reduced square certificate for the row-10 Newton polynomial
-- statement:
--   Let $\alpha\in\mathbb R$ satisfy $$\alpha^3=\frac{1001}{20}-66\alpha+21\alpha^2.$$ Let $P_\alpha(t)$ be the explicit degree-at-most-31 Newton approximant for the row-10 inverse cubic, and let $S_\alpha(t)$ be the degree-at-most-62 coefficient polynomial in the reduced-square definition bundle. Then, for every $t\in\mathbb C$,
--   $$P_\alpha(t)^2=S_\alpha(t).$$
--   The coefficient expressions are rational quadratic polynomials in $\alpha$. This exact algebraic identity controls the size of the later residual and inverse-derivative calculations without changing their statements.
-- source:
--   https://gist.github.com/Amal-David/adce933460b7501cb123f483f62775eb/f5a76eda649f3e995a8ec6b98387b23b64c6debb#file-fifth-md; upper/H5_UPPER_BRIDGE.md, inverse cubic for row 10. This is an auxiliary exact certificate identity of the new Lean formalization; its coefficient arrays are fully specified in the accompanying fifth-power inverse-certificate definition bundle.

import Definitions.hex_19.hex_0f.Def_DerivativeChainPrivate_fifth_row10_newton_polynomials
import Definitions.hex_d9.hex_1c.Def_DerivativeChainPrivate_fifth_row10_square
import Mathlib
open Polynomial MeasureTheory Filter Set DerivativeChainPrivate
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem DerivativeChainPrivate.row10_newton_square (α : ℝ)
    (hα : α^3=(1001/20)+(-66)*α+(21)*α^2) (t : ℂ) :
    (row10P α t)^2=row10S α t := by sorry
