-- Prove2me | Theorems.hex_86.hex_c0.Thm_UnitaryProducts_PaperProof_jump_increment_eq_integral
-- name    : UnitaryProducts.PaperProof.jump_increment_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:33:46.099167+00:00
-- url     : https://prove2.me/theorems/86c0f8fc-9934-5481-a807-b585c8022b20
-- title:
--   Paper Proof: jump increment eq integral
-- statement:
--   The affine cell slope is the mean derivative, by the Banach-valued FTC.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L28-L38
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L28-L38

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000

theorem UnitaryProducts.PaperProof.jump_increment_eq_integral {H Hd : ℝ → E}
    (hd : ∀ s ∈ J, HasDerivWithinAt H (Hd s) J s)
    (hc : ContinuousOn Hd J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    H b - H a = ∫ s in a..b, Hd s := by sorry
