-- Prove2me | Theorems.hex_c4.hex_31.Thm_UnitaryProducts_PaperProof_transfer_hull
-- name    : UnitaryProducts.PaperProof.transfer_hull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:50.299457+00:00
-- url     : https://prove2.me/theorems/c431a25d-11e6-5870-a63a-d560591998a8
-- title:
--   Paper Proof: transfer hull
-- statement:
--   The convex hull used in the unnumbered endpoint-transfer estimate has attained ends and selects
--   precisely the band.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmTransfer.lean#L33-L58
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmTransfer.lean#L33-L58

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.transfer_hull (ev : Fin d → ℝ) {S : Finset (Fin d)} (hS : S.Nonempty)
    {m r : ℝ} (hmem : ∀ i, i ∈ S ↔ |ev i - m| ≤ r) :
    let a := S.inf' hS ev
    let b := S.sup' hS ev
    0 ≤ (b - a) / 2 ∧
      (∀ i, i ∈ S ↔ |ev i - (a + b) / 2| ≤ (b - a) / 2) ∧
      (∃ i ∈ S, ev i = (a + b) / 2 - (b - a) / 2) ∧
      (∃ i ∈ S, ev i = (a + b) / 2 + (b - a) / 2) := by sorry
