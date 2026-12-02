-- Prove2me | Theorems.hex_a3.hex_91.Thm_UnitaryProducts_norm_inv_unit_chord_le
-- name    : UnitaryProducts.norm_inv_unit_chord_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:23:30.385983+00:00
-- url     : https://prove2.me/theorems/a391a4df-b71f-5774-a574-47393e2f2322
-- title:
--   Unitary Products: norm inv unit chord le
-- statement:
--   The scalar resolvent bound: for $|z| = 1$ and $\operatorname{Re} z \ge c > -1$,
--   $|1 + u(z - 1)|^{-1} \le (1 - 2u(1-u)(1-c))^{-1/2}$ on $[0, 1]$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L281-L297
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L281-L297

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.norm_inv_unit_chord_le {z : ℂ} (hz : ‖z‖ = 1) {c t : ℝ}
    (hc0 : -1 < c) (hc1 : c ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hzre : c ≤ z.re) :
    ‖(1 + t • (z - 1))⁻¹‖ ≤
      (Real.sqrt (1 - 2 * t * (1 - t) * (1 - c)))⁻¹ := by sorry
