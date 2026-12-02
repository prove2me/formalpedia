-- Prove2me | Theorems.hex_ba.hex_4c.Thm_UnitaryProducts_PaperProof_rem_oscillation_count_lipschitz
-- name    : UnitaryProducts.PaperProof.rem_oscillation_count_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:52:02.87637+00:00
-- url     : https://prove2.me/theorems/ba4ca6b4-1105-5283-b0bd-9d1efde0dbe8
-- title:
--   Paper Proof: rem oscillation count lipschitz
-- statement:
--   Equal-cell estimate used by the factor-count comparison after Theorem B:
--   every integer above the Lipschitz threshold meets the midpoint tolerance.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L400-L434
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L400-L434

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

theorem UnitaryProducts.PaperProof.rem_oscillation_count_lipschitz {H : ℝ → 𝕄}
   {L ε : ℝ}
    (hε : 0 < ε)
   (hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖H x - H y‖ ≤ L * |x - y|)
   (n : ℕ)
   (hn : max 1 (L / (2 * ε)) ≤ (n : ℝ)) :
    let s := fun j : ℕ ↦ (j : ℝ) / n
    IsCheckpointPartition n s ∧
      (∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
        ‖H x - H ((s j + s (j + 1)) / 2)‖ ≤ L / (2 * n)) ∧
      L / (2 * n) ≤ ε := by sorry
