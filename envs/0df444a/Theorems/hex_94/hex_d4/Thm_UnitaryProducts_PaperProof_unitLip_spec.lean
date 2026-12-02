-- Prove2me | Theorems.hex_94.hex_d4.Thm_UnitaryProducts_PaperProof_unitLip_spec
-- name    : UnitaryProducts.PaperProof.unitLip_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:25.48961+00:00
-- url     : https://prove2.me/theorems/94d41f9a-4a2d-5b84-ada4-49a340277789
-- title:
--   Paper Proof: unit Lip spec
-- statement:
--   A global Lipschitz bound makes the quotient supremum finite, nonnegative,
--   and itself a Lipschitz bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmUnitStepsMax.lean#L53-L75
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmUnitStepsMax.lean#L53-L75

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.unitLip_spec {E : Type*} [NormedAddCommGroup E] (F : ℝ → E)
    {M : ℝ} (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖F t - F s‖ ≤ M * |t - s|) :
    0 ≤ unitLip F ∧ unitLip F ≤ M ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖F t - F s‖ ≤ unitLip F * |t - s| := by sorry
