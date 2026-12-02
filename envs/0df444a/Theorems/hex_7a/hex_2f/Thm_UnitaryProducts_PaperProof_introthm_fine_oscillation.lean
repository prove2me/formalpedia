-- Prove2me | Theorems.hex_7a.hex_2f.Thm_UnitaryProducts_PaperProof_introthm_fine_oscillation
-- name    : UnitaryProducts.PaperProof.introthm_fine_oscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:27.618217+00:00
-- url     : https://prove2.me/theorems/7a2f012f-7861-53e6-8276-1347334e2f13
-- title:
--   Paper Proof: introthm fine oscillation
-- statement:
--   Theorem B (`introthm:fine-count`): regulated paths, checkpoints of
--   small midpoint oscillation, and the explicit product with its bit-error bound.
--   Any uniform sparsity upper bound is allowed; the paper uses the exact maximum.
--   Checkpoint existence and the factor identity are also supplied.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L299-L315
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L299-L315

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

theorem UnitaryProducts.PaperProof.introthm_fine_oscillation {H : ℝ → 𝕄} {T ε : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : IsTimeDepHamiltonian H)
    (hε : 0 < ε)
    (k σ : ℕ)
    (hsp : ∀ x ∈ Icc (0 : ℝ) 1, RowSparse σ (H x - (truncation k).2.2.1 (H x))) :
    (∃ (n : ℕ) (s : ℕ → ℝ), IsCheckpointPartition n s ∧
      HasMidpointOscillation H n s ε) ∧
    ∀ (n : ℕ) (s : ℕ → ℝ), IsCheckpointPartition n s →
      HasMidpointOscillation H n s ε →
      let W := midpointProductOver ((truncation k).2.2.2 H) T n s
      W = pieceProduct (scheduleDuration (fun j ↦ T * s j) n)
        (fun j ↦ (truncation k).2.2.2 H ((s j + s (j + 1)) / 2)) n ∧
      ‖W - evolution H T T‖ ≤ T * (ε + Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹) := by sorry
