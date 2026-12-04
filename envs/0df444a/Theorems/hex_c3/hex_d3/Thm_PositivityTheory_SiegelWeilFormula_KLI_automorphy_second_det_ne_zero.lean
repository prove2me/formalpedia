-- Prove2me | Theorems.hex_c3.hex_d3.Thm_PositivityTheory_SiegelWeilFormula_KLI_automorphy_second_det_ne_zero
-- name    : PositivityTheory.SiegelWeilFormula.KLI.automorphy_second_det_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:31:28.671242+00:00
-- url     : https://prove2.me/theorems/c3d3ae18-49ad-5fcf-87a2-b8b60da0a4f3
-- title:
--   KLI: automorphy second det ne zero
-- statement:
--   The KLI construction uses the automorphy second det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L144-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L144-L145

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

theorem PositivityTheory.SiegelWeilFormula.KLI.automorphy_second_det_ne_zero (g : GR n) : (u2 (mR g)).det ≠ 0 := by sorry
