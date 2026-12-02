-- Prove2me | Theorems.hex_67.hex_e6.Thm_UnitaryProducts_PaperProof_oscillation_inverse_time_count
-- name    : UnitaryProducts.PaperProof.oscillation_inverse_time_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:52:05.328546+00:00
-- url     : https://prove2.me/theorems/67e6c49f-ca1a-55c0-ac8f-9f081b12736b
-- title:
--   Paper Proof: oscillation inverse time count
-- statement:
--   After Theorem B: the Lipschitz count at tolerance c/T² is LT²/(2c).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L443-L445
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L443-L445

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

theorem UnitaryProducts.PaperProof.oscillation_inverse_time_count {T c L : ℝ} (hT : 0 < T) (hc : 0 < c) :
    L / (2 * (c / T ^ 2)) = L * T ^ 2 / (2 * c) := by sorry
