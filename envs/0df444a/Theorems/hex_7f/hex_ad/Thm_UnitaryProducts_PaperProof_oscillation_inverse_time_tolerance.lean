-- Prove2me | Theorems.hex_7f.hex_ad.Thm_UnitaryProducts_PaperProof_oscillation_inverse_time_tolerance
-- name    : UnitaryProducts.PaperProof.oscillation_inverse_time_tolerance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:52:02.966557+00:00
-- url     : https://prove2.me/theorems/7faddf59-720b-5639-9271-ee76d17335d8
-- title:
--   Paper Proof: oscillation inverse time tolerance
-- statement:
--   After Theorem B: the cell contribution is at most c/T exactly at tolerance c/T².
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L437-L440
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L437-L440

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

theorem UnitaryProducts.PaperProof.oscillation_inverse_time_tolerance {T ε c : ℝ} (hT : 0 < T) :
    T * ε ≤ c / T ↔ ε ≤ c / T ^ 2 := by sorry
