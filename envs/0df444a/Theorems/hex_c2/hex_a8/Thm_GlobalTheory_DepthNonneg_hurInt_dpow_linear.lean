-- Prove2me | Theorems.hex_c2.hex_a8.Thm_GlobalTheory_DepthNonneg_hurInt_dpow_linear
-- name    : GlobalTheory.DepthNonneg.hurInt_dpow_linear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:13:22.975892+00:00
-- url     : https://prove2.me/theorems/c2a820b5-e16f-55ec-9ee9-4cc4def85b0e
-- title:
--   Depth Nonneg: hur Int dpow linear
-- statement:
--   The Depth Nonneg construction uses the hur Int dpow linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthNonnegIntegralOperatorIntegralVectors.lean#L249-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthNonnegIntegralOperatorIntegralVectors.lean#L249-L262

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthNonneg
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
variable [CharZero C]

theorem GlobalTheory.DepthNonneg.hurInt_dpow_linear {σ ι : Type} [Fintype σ] (s : Finset ι) (c : ι → C)
    (hc : ∀ i, c i ∈ intSub v) (x : ι → σ) :
    ∀ n, HurInt v (dpow n (∑ i ∈ s, c i • (X (x i) : MvPowerSeries σ C))) := by sorry
