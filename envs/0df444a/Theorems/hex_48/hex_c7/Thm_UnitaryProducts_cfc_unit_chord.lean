-- Prove2me | Theorems.hex_48.hex_c7.Thm_UnitaryProducts_cfc_unit_chord
-- name    : UnitaryProducts.cfc_unit_chord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:42.760394+00:00
-- url     : https://prove2.me/theorems/48c76661-5af0-5567-a16b-79ad0f10a881
-- title:
--   Unitary Products: cfc unit chord
-- statement:
--   The functional calculus of $z \mapsto 1 + u(z - 1)$ at $V$ is $1 + u(V - 1)$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L300-L307
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L300-L307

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

theorem UnitaryProducts.cfc_unit_chord {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    [IsStarNormal V] (t : ℝ) :
    cfc (fun z : ℂ ↦ 1 + t • (z - 1)) V = 1 + t • (V - 1) := by sorry
