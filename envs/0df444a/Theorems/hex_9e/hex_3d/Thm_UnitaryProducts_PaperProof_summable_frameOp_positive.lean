-- Prove2me | Theorems.hex_9e.hex_3d.Thm_UnitaryProducts_PaperProof_summable_frameOp_positive
-- name    : UnitaryProducts.PaperProof.summable_frameOp_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:51.063524+00:00
-- url     : https://prove2.me/theorems/9e3d61eb-3bf5-57f0-8d14-eb1a09662d0f
-- title:
--   Paper Proof: summable frame Op positive
-- statement:
--   Absolute convergence of the positive series for `N(ad Ω)` applied to a matrix.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L208-L216
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L208-L216

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.summable_frameOp_positive [NeZero d] (Ω D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    Summable (fun n : ℕ ↦
      ((frameCoeff n : ℝ) : ℂ) • (adL Ω ^ n) D) := by sorry
