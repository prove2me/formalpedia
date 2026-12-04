-- Prove2me | Theorems.hex_73.hex_2b.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_norm_le_max_Ain
-- name    : PositivityTheory.SiegelWeilFormula.Ald.PCI.norm_le_max_Ain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:06:47.934309+00:00
-- url     : https://prove2.me/theorems/732b9876-2d39-59e4-8557-cde4cfbb3875
-- title:
--   PCI: norm le max Ain
-- statement:
--   The PCI construction uses the norm le max Ain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/NormAinApplyLe.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/NormAinApplyLe.lean#L35-L45

import Definitions.hex_a5.hex_1e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_IteratedFDerivIntegral
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_4e.hex_e4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormAinApplyLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter Topology
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {κ' κ'' : Type} [Fintype κ'] [Fintype κ'']

theorem PositivityTheory.SiegelWeilFormula.Ald.PCI.norm_le_max_Ain (s : ℝ) (x : κ' ⊕ κ'' → W) : ‖x‖ ≤ max ‖Ain s x‖ ‖x ∘ Sum.inr‖ := by sorry
