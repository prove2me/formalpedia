-- Prove2me | Theorems.hex_d8.hex_4f.Thm_UnitaryProducts_PaperProof_oscillation_jrs_allocations
-- name    : UnitaryProducts.PaperProof.oscillation_jrs_allocations
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:57.557949+00:00
-- url     : https://prove2.me/theorems/d84fbeda-dd62-57a2-b06d-77d683d9127c
-- title:
--   Paper Proof: oscillation jrs allocations
-- statement:
--   The three exact scalar budgets in the Example 3.7.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L344-L348
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L344-L348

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

theorem UnitaryProducts.PaperProof.oscillation_jrs_allocations {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    C / (2 * C / δ) = δ / 2 ∧
    (2 * C / δ) * (δ ^ 2 / (8 * C)) = δ / 4 ∧
    δ / 2 + δ / 4 + δ / 4 = δ := by sorry
