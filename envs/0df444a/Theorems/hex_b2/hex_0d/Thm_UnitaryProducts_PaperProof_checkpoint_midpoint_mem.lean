-- Prove2me | Theorems.hex_b2.hex_0d.Thm_UnitaryProducts_PaperProof_checkpoint_midpoint_mem
-- name    : UnitaryProducts.PaperProof.checkpoint_midpoint_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:22:16.063639+00:00
-- url     : https://prove2.me/theorems/b20df40c-7d52-55e1-98cd-2ce1825032d9
-- title:
--   Paper Proof: checkpoint midpoint mem
-- statement:
--   Midpoints are in the parameter interval, including for empty cells.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L88-L94
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L88-L94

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

theorem UnitaryProducts.PaperProof.checkpoint_midpoint_mem {n : ℕ} {s : ℕ → ℝ}
    (hs : IsCheckpointPartition n s) {j : ℕ} (hj : j < n) :
    (s j + s (j + 1)) / 2 ∈ Icc (0 : ℝ) 1 := by sorry
