-- Prove2me | Theorems.hex_ba.hex_65.Thm_UnitaryProducts_PaperProof_frame_bound_of_primitive_eq
-- name    : UnitaryProducts.PaperProof.frame_bound_of_primitive_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:02.929185+00:00
-- url     : https://prove2.me/theorems/ba6566ad-a80c-53a3-a257-998328038702
-- title:
--   Paper Proof: frame bound of primitive eq
-- statement:
--   The rotating-frame bound written with a primitive equal to the frame
--   integral on its interval. Derivatives agree at every interior point.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/FrameUnitSteps.lean#L26-L43
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/FrameUnitSteps.lean#L26-L43

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.frame_bound_of_primitive_eq {a b : ℝ} (hab : a ≤ b) {K G U V S : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b)
    (hS : EqOn S (frameIntegral K G V a) (Icc a b)) :
    |‖V b - U b‖ - ‖S b‖| ≤ ∫ t in a..b, ‖deriv S t * S t‖ := by sorry
