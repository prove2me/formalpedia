-- Prove2me | Theorems.hex_62.hex_79.Thm_UnitaryProducts_PaperProof_exists_fine_bits_balanced
-- name    : UnitaryProducts.PaperProof.exists_fine_bits_balanced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:33.443711+00:00
-- url     : https://prove2.me/theorems/6279cad9-2ac5-5802-a887-b9cee0158625
-- title:
--   Paper Proof: exists fine bits balanced
-- statement:
--   Balancing the two errors gives the stated doubled bit bound when σ is positive.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L332-L341
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L332-L341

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

theorem UnitaryProducts.PaperProof.exists_fine_bits_balanced {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) (k σ : ℕ) (hσ : 0 < σ)
    (hsp : ∀ x ∈ Icc (0 : ℝ) 1, RowSparse σ (H x - (truncation k).2.2.1 (H x))) :
    ∃ (n : ℕ) (s : ℕ → ℝ), IsCheckpointPartition n s ∧
      ‖midpointProductOver ((truncation k).2.2.2 H) T n s - U T‖ ≤
        2 * Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ * T := by sorry
