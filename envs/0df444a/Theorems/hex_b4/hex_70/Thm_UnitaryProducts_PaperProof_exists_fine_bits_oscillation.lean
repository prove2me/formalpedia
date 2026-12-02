-- Prove2me | Theorems.hex_b4.hex_70.Thm_UnitaryProducts_PaperProof_exists_fine_bits_oscillation
-- name    : UnitaryProducts.PaperProof.exists_fine_bits_oscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:57.064489+00:00
-- url     : https://prove2.me/theorems/b4708c64-c2da-5203-8ff0-32bef7148f81
-- title:
--   Paper Proof: exists fine bits oscillation
-- statement:
--   Equation (3.1), existence form: every positive cell tolerance is available.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L318-L329
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L318-L329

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

theorem UnitaryProducts.PaperProof.exists_fine_bits_oscillation {H U : ℝ → 𝕄} {T ε : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) (hε : 0 < ε)
    (k σ : ℕ)
    (hsp : ∀ x ∈ Icc (0 : ℝ) 1, RowSparse σ (H x - (truncation k).2.2.1 (H x))) :
    ∃ (n : ℕ) (s : ℕ → ℝ), IsCheckpointPartition n s ∧
      (∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
        ‖H x - H ((s j + s (j + 1)) / 2)‖ ≤ ε) ∧
      ‖midpointProductOver ((truncation k).2.2.2 H) T n s - U T‖ ≤
        T * (ε + Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) := by sorry
