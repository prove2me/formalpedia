-- Prove2me | Theorems.hex_8c.hex_25.Thm_UnitaryProducts_PaperProof_cellError_bddAbove
-- name    : UnitaryProducts.PaperProof.cellError_bddAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:41.541279+00:00
-- url     : https://prove2.me/theorems/8c25230a-403f-5afc-a822-786e367b1c28
-- title:
--   Paper Proof: cell Error bdd Above
-- statement:
--   Each cell's error set is bounded because a regulated path is bounded.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L101-L112
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L101-L112

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_cb.hex_53.Def_UnitaryProducts_PaperProof_OscillationFineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.cellError_bddAbove {H : ℝ → 𝕄} (hreg : IsRegulated H 0 1)
    {n : ℕ} {s : ℕ → ℝ} (hs : IsCheckpointPartition n s) (G : ℕ → 𝕄)
    (j : Fin n) :
    BddAbove (insert 0 ((fun x ↦ ‖H x - G j‖) '' Ioo (s j) (s (j + 1)))) := by sorry
