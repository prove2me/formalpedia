-- Prove2me | Theorems.hex_a2.hex_6a.Thm_P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_7c4789529f79
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_7c4789529f79
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:29.920992+00:00
-- url     : https://prove2.me/theorems/a26ab583-c959-533e-9705-7da887bdc0fa
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 7c4789529f79: P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 7c4789529f79
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 7c4789529f79 construction uses the P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 7c4789529f79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/MobJJDiag.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/MobJJDiag.lean#L15-L17

import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
import Definitions.hex_fc.hex_bc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_MobJJDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_7c4789529f79 (M N : M2 n) : (M * N).toBlocks₁₁ = M.toBlocks₁₁ * N.toBlocks₁₁ + M.toBlocks₁₂ * N.toBlocks₂₁ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KLI».«toBlocks₁₁_mul» := P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_7c4789529f79
