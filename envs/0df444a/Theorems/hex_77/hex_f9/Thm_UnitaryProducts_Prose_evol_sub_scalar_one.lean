-- Prove2me | Theorems.hex_77.hex_f9.Thm_UnitaryProducts_Prose_evol_sub_scalar_one
-- name    : UnitaryProducts.Prose.evol_sub_scalar_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:24:19.981372+00:00
-- url     : https://prove2.me/theorems/77f9d85c-159b-5f82-a7e5-59e8984209dd
-- title:
--   Prose: evol sub scalar one
-- statement:
--   Section 4, the scalar shift identifying the fixed-turn integral with the
--   rotated walk in the logarithm and transfer arguments.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogMoving.lean#L35-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogMoving.lean#L35-L45

module
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
set_option autoImplicit true
@[expose] public section
public section
open Real Set Complex Filter NormedSpace
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.Prose
omit [NeZero d]

theorem UnitaryProducts.Prose.evol_sub_scalar_one (H : 𝕄) (c : ℝ) :
    evol (H - (c : ℂ) • 1) 1 = Complex.exp (I * (c : ℂ)) • evol H 1 := by sorry
