-- Prove2me | Theorems.hex_7a.hex_4f.Thm_PositivityTheory_SiegelWeilFormula_KLI_automorphy_det_ne_zero_of_im
-- name    : PositivityTheory.SiegelWeilFormula.KLI.automorphy_det_ne_zero_of_im
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:31:28.485229+00:00
-- url     : https://prove2.me/theorems/7a4f9ef2-2da9-5d43-ad69-e7d3002dc00b
-- title:
--   KLI: automorphy det ne zero of im
-- statement:
--   The KLI construction uses the automorphy det ne zero of im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L125-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/ContinuousWeightFactorUnitary.lean#L125-L139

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
open scoped ComplexOrder

theorem PositivityTheory.SiegelWeilFormula.KLI.automorphy_det_ne_zero_of_im (g : GR n) (c : ℂ) (hc : star c - c ≠ 0)
    (h0 : (c • (mR g).toBlocks₂₁ + (mR g).toBlocks₂₂).det = 0) : False := by sorry
