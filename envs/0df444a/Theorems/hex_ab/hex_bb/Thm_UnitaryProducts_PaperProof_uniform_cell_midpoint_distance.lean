-- Prove2me | Theorems.hex_ab.hex_bb.Thm_UnitaryProducts_PaperProof_uniform_cell_midpoint_distance
-- name    : UnitaryProducts.PaperProof.uniform_cell_midpoint_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:52:01.598163+00:00
-- url     : https://prove2.me/theorems/abbbc45d-638a-582b-ac46-6f2cb9379ff7
-- title:
--   Paper Proof: uniform cell midpoint distance
-- statement:
--   Uniform-cell geometry: distance to the midpoint is at most 1/(2N).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L391-L396
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L391-L396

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

theorem UnitaryProducts.PaperProof.uniform_cell_midpoint_distance (n j : ℕ) {x : ℝ}
    (hx : x ∈ Ioo ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n)) :
    |x - ((j : ℝ) / n + ((j + 1 : ℕ) : ℝ) / n) / 2| ≤ 1 / (2 * n) := by sorry
