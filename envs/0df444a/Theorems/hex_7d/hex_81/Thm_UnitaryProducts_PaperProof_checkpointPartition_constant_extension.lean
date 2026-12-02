-- Prove2me | Theorems.hex_7d.hex_81.Thm_UnitaryProducts_PaperProof_checkpointPartition_constant_extension
-- name    : UnitaryProducts.PaperProof.checkpointPartition_constant_extension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:11.171242+00:00
-- url     : https://prove2.me/theorems/7d8156e6-46e0-5254-a411-a7c6c4442ee4
-- title:
--   Paper Proof: checkpoint Partition constant extension
-- statement:
--   Definition 3.3: any finite ordered checkpoint list extends constantly after its last
--   point, preserving all checkpoints and satisfying the infinite-sequence encoding.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L66-L74
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L66-L74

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

theorem UnitaryProducts.PaperProof.checkpointPartition_constant_extension (n : ℕ) (s : ℕ → ℝ)
    (hs : ∀ i ≤ n, ∀ j ≤ n, i ≤ j → s i ≤ s j) (h0 : s 0 = 0) (hn : s n = 1) :
    IsCheckpointPartition n (fun j ↦ s (min j n)) ∧
      ∀ j ≤ n, s (min j n) = s j := by sorry
