-- Prove2me | Theorems.hex_90.hex_17.Thm_UnitaryProducts_PaperProof_frameBound_positive_tail
-- name    : UnitaryProducts.PaperProof.frameBound_positive_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:42.002693+00:00
-- url     : https://prove2.me/theorems/9017f261-1ef6-5e51-899f-9ad807456bf7
-- title:
--   Paper Proof: frame Bound positive tail
-- statement:
--   The positive-degree scalar series is `N(w)-N(0)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L197-L205
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L197-L205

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

theorem UnitaryProducts.PaperProof.frameBound_positive_tail {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (∑' n : ℕ, frameCoeff (n + 1) * w ^ (n + 1)) = frameBound w - frameBound 0 := by sorry
