-- Prove2me | Theorems.hex_81.hex_04.Thm_P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_97882805098b
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_97882805098b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:52.711604+00:00
-- url     : https://prove2.me/theorems/8104ba9d-779d-577a-8398-5fd8b8239f97
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 97882805098b: P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 97882805098b
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 97882805098b construction uses the P2 M Positivity Theory Siegel Weil Formula KLI to Blocks   mul 97882805098b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/MobJJDiag.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/MobJJDiag.lean#L27-L29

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

theorem P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_97882805098b (M N : M2 n) : (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KLI».«toBlocks₂₂_mul» := P2M_PositivityTheory_SiegelWeilFormula_KLI_toBlocks___mul_97882805098b
