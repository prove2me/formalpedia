-- Prove2me | Theorems.hex_55.hex_1c.Thm_UnitaryProducts_Paper_frameBound_sub_div_eq_integral
-- name    : UnitaryProducts.Paper.frameBound_sub_div_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:30:28.232408+00:00
-- url     : https://prove2.me/theorems/551c5ea3-471b-5681-8e6c-c2ffb836e39b
-- title:
--   Paper: frame Bound sub div eq integral
-- statement:
--   The mean slope of $\mathcal N$ on $[0, w]$ (the spectral comparison):
--   $\int_0^1\mathcal N'(tw)\,dt = (\mathcal N(w) - 1/12)/w$ for $0 \le w < 2\pi$, both sides $0$ at
--   $w = 0$. The proof substitutes $x = tw$ and integrates $\mathcal N' = $ `frameLip`, the derivative
--   of $\mathcal N$ = `frameBound` (`hasDerivAt_frameBound`), from $\mathcal N(0) = 1/12$; $\mathcal N'$
--   is integrable as a nonnegative derivative.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/SharpComparison.lean#L80-L100
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/SharpComparison.lean#L80-L100

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5c.hex_91.Def_UnitaryProducts_Walks_SharpComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts

theorem UnitaryProducts.Paper.frameBound_sub_div_eq_integral {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (frameBound w - 1/12)/w = ∫ t in (0:ℝ)..1, frameLip (t*w) := by sorry
