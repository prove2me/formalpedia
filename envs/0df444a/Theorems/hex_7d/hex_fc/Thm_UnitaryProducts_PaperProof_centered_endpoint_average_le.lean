-- Prove2me | Theorems.hex_7d.hex_fc.Thm_UnitaryProducts_PaperProof_centered_endpoint_average_le
-- name    : UnitaryProducts.PaperProof.centered_endpoint_average_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:01.143214+00:00
-- url     : https://prove2.me/theorems/7dfcc3ef-1e6b-5b45-ae93-e7ccc52cd142
-- title:
--   Paper Proof: centered endpoint average le
-- statement:
--   The endpoint average at any attaining scalar center is at most the centered maximum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConsequences.lean#L287-L297
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConsequences.lean#L287-L297

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.centered_endpoint_average_le (Hd : ℝ → 𝕄)
    (hc : ContinuousOn Hd (Icc (0 : ℝ) 1)) (b : ℝ)
    (hb : unitSupNorm (fun s ↦ Hd s - b • (1 : 𝕄)) = unitCenteredNorm Hd) :
    (‖Hd 0 - b • (1 : 𝕄)‖ + ‖Hd 1 - b • (1 : 𝕄)‖) / 2 ≤ unitCenteredNorm Hd := by sorry
