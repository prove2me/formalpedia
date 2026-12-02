-- Prove2me | Theorems.hex_5a.hex_29.Thm_UnitaryProducts_PaperProof_sharp_corrected_error_asymptotic
-- name    : UnitaryProducts.PaperProof.sharp_corrected_error_asymptotic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:12.598158+00:00
-- url     : https://prove2.me/theorems/5a29280e-bf77-56e7-9157-172bcebe84fa
-- title:
--   Paper Proof: sharp corrected error asymptotic
-- statement:
--   The first sharpness error is asymptotic to `1/(6T)`: divide by that
--   quantity and use continuity of the standard sinc function at zero.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnitExamples.lean#L150-L172
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnitExamples.lean#L150-L172

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.sharp_corrected_error_asymptotic :
    Asymptotics.IsEquivalent atTop
      (fun T : ℕ ↦ 2 * Real.sin (1 / (12 * (T : ℝ))))
      (fun T : ℕ ↦ 1 / (6 * (T : ℝ))) := by sorry
