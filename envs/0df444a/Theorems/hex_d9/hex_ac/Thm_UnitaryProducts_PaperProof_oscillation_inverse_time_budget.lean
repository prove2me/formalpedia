-- Prove2me | Theorems.hex_d9.hex_ac.Thm_UnitaryProducts_PaperProof_oscillation_inverse_time_budget
-- name    : UnitaryProducts.PaperProof.oscillation_inverse_time_budget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:52:08.106189+00:00
-- url     : https://prove2.me/theorems/d9ac4214-cb92-54ba-9d5b-0afd2d94b904
-- title:
--   Paper Proof: oscillation inverse time budget
-- statement:
--   Both error contributions of Theorem B can be budgeted to obtain 2c/T.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L465-L470
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L465-L470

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

theorem UnitaryProducts.PaperProof.oscillation_inverse_time_budget {T ε b c : ℝ} (hT : 0 < T)
    (hε : ε ≤ c / T ^ 2) (hb : b ≤ c / T ^ 2) :
    T * (ε + b) ≤ 2 * c / T := by sorry
