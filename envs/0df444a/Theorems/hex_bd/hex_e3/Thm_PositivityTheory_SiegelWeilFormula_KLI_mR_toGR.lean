-- Prove2me | Theorems.hex_bd.hex_e3.Thm_PositivityTheory_SiegelWeilFormula_KLI_mR_toGR
-- name    : PositivityTheory.SiegelWeilFormula.KLI.mR_toGR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:31.703538+00:00
-- url     : https://prove2.me/theorems/bde37aaf-905f-5fa3-a7ce-03eb1aa98d0f
-- title:
--   KLI: m R to GR
-- statement:
--   The KLI construction uses the m R to GR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L38-L38

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary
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

theorem PositivityTheory.SiegelWeilFormula.KLI.mR_toGR (M : M2 n) (h : InG M) : mR (toGR M h) = M := by sorry
