-- Prove2me | Theorems.hex_8e.hex_b7.Thm_UnitaryProducts_PaperProof_unifiedFrameError_commutator_closed
-- name    : UnitaryProducts.PaperProof.unifiedFrameError_commutator_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:33:06.954197+00:00
-- url     : https://prove2.me/theorems/8eb79e73-1f48-58cb-a0b0-dbfecdcdf4f6
-- title:
--   Paper Proof: unified Frame Error commutator closed
-- statement:
--   Lemma A.3's closed form of `F([Ω,Λ])`. Jacobi turns the finite insertion
--   sum into a telescope, and summing its boundary terms gives the identity used
--   in the norm bound (F-split).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L236-L250
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L236-L250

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

theorem UnitaryProducts.PaperProof.unifiedFrameError_commutator_closed [NeZero d] (Ω B D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    unifiedFrameError Ω (adL Ω B) D =
      (frameOp Ω (adL B D) - (frameBound 0 : ℂ) • adL B D) -
        adL B (frameOp Ω D - (frameBound 0 : ℂ) • D) := by sorry
