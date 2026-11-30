-- Prove2me | Theorems.hex_a3.hex_28.Thm_GlobalTheory_FGDepth_DepthLeContent_isInt_prod
-- name    : GlobalTheory.FGDepth.DepthLeContent.isInt_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:34:35.685813+00:00
-- url     : https://prove2.me/theorems/a328a9a1-5f92-5200-8e1b-dec0ebd72ff3
-- title:
--   Depth Le Content: is Int prod
-- statement:
--   The Depth Le Content construction uses the is Int prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentialOperatorDepthLeDividedPowerContent.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentialOperatorDepthLeDividedPowerContent.lean#L126-L131

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EqZeroOrSingleOfDegreeLtTwo
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUniqueStatement
import Definitions.hex_3b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualStatement
import Definitions.hex_8b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthLeDividedPowerContent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.DepthLeContent
noncomputable section
variable {C : Type} [Field C] (v : AddValuation C (WithTop ℝ))

theorem GlobalTheory.FGDepth.DepthLeContent.isInt_prod {σ τ : Type} (L : σ → MvPowerSeries τ C) (hL : ∀ s, MvIsInt v (L s))
    (α : σ →₀ ℕ) : MvIsInt v (α.prod fun s k => L s ^ k) := by sorry
