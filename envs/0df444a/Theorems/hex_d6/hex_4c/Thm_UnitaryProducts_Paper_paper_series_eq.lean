-- Prove2me | Theorems.hex_d6.hex_4c.Thm_UnitaryProducts_Paper_paper_series_eq
-- name    : UnitaryProducts.Paper.paper_series_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:28:07.765463+00:00
-- url     : https://prove2.me/theorems/d64c1b8f-680a-59f1-8ad0-ed2559c3b36b
-- title:
--   Paper: paper series eq
-- statement:
--   The paper's series $\mathcal N(x)=\sum_{n\ge1}2/(4\pi^2n^2-x^2)$ and its derivative are the
--   positive series bounds `frameBound`, `frameLip` on $[0,2\pi)$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/SpectralWidth.lean#L39-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/SpectralWidth.lean#L39-L45

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.Dressed UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.paper_series_eq {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 2 * π) :
    (∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-x^2)) = frameBound x ∧
      deriv (fun y : ℝ ↦ ∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-y^2)) x = frameLip x := by sorry
