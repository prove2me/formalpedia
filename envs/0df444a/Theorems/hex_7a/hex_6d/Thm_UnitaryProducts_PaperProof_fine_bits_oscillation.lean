-- Prove2me | Theorems.hex_7a.hex_6d.Thm_UnitaryProducts_PaperProof_fine_bits_oscillation
-- name    : UnitaryProducts.PaperProof.fine_bits_oscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:20.18899+00:00
-- url     : https://prove2.me/theorems/7a6d3bf0-78fa-5908-9500-dc214dee8e50
-- title:
--   Paper Proof: fine bits oscillation
-- statement:
--   equation (3.1): bit error on any cells of midpoint error at most ε.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L273-L293
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L273-L293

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

theorem UnitaryProducts.PaperProof.fine_bits_oscillation {H U : ℝ → 𝕄} {T ε : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (n : ℕ) (s : ℕ → ℝ) (hs : IsCheckpointPartition n s) (hε : 0 ≤ ε)
    (hosc : ∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
      ‖H x - H ((s j + s (j + 1)) / 2)‖ ≤ ε)
    (k σ : ℕ)
    (hsp : ∀ x ∈ Icc (0 : ℝ) 1, RowSparse σ (H x - (truncation k).2.2.1 (H x))) :
    ‖midpointProductOver ((truncation k).2.2.2 H) T n s - U T‖ ≤
      T * (ε + Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) := by sorry
