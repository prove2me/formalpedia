-- Prove2me | Theorems.hex_c9.hex_b7.Thm_UnitaryProducts_PaperProof_exists_oscillation_partition
-- name    : UnitaryProducts.PaperProof.exists_oscillation_partition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:25:21.12015+00:00
-- url     : https://prove2.me/theorems/c9b7ac88-d3d3-56bf-b32f-efe0d1ead9c9
-- title:
--   Paper Proof: exists oscillation partition
-- statement:
--   Lemma 3.4 (`lem:oscillation-partition`): regulated paths admit finitely many
--   strict cells with pairwise oscillation, and hence midpoint error, at most ε.
--   Hermiticity is unnecessary for this partition result. Pairwise cell oscillation
--   is bounded as well as the midpoint error.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L239-L270
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L239-L270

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

theorem UnitaryProducts.PaperProof.exists_oscillation_partition {H : ℝ → 𝕄} (hreg : IsRegulated H 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (s : ℕ → ℝ), IsCheckpointPartition n s ∧
      (∀ j < n, s j < s (j + 1)) ∧
      (∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
        ∀ y ∈ Ioo (s j) (s (j + 1)), ‖H x - H y‖ ≤ ε) ∧
      (∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
        ‖H x - H ((s j + s (j + 1)) / 2)‖ ≤ ε) := by sorry
