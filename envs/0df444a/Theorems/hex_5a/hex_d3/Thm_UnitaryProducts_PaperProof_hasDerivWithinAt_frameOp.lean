-- Prove2me | Theorems.hex_5a.hex_d3.Thm_UnitaryProducts_PaperProof_hasDerivWithinAt_frameOp
-- name    : UnitaryProducts.PaperProof.hasDerivWithinAt_frameOp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:51.128912+00:00
-- url     : https://prove2.me/theorems/5ad3e8c5-2f61-5c6e-9e7b-9716311b96e4
-- title:
--   Paper Proof: has Deriv Within At frame Op
-- statement:
--   Equation `eq:series-derivative` specialized to the cotangent multiplier.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L48-L59
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L48-L59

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

theorem UnitaryProducts.PaperProof.hasDerivWithinAt_frameOp [NeZero d] {Ω D : ℝ → 𝕄} {Ωd Dd : 𝕄}
    {S : Set ℝ} {s : ℝ}
    (hΩ : HasDerivWithinAt Ω Ωd S s) (hD : HasDerivWithinAt D Dd S s)
    (ha : ‖I • adL (Ω s)‖ < 2 * π) :
    HasDerivWithinAt (fun t ↦ frameOp (Ω t) (D t))
      (unifiedFrameError (Ω s) Ωd (D s) + frameOp (Ω s) Dd) S s := by sorry
