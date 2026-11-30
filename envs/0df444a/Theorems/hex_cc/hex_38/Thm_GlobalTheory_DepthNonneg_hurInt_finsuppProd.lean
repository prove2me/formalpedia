-- Prove2me | Theorems.hex_cc.hex_38.Thm_GlobalTheory_DepthNonneg_hurInt_finsuppProd
-- name    : GlobalTheory.DepthNonneg.hurInt_finsuppProd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:14:08.731592+00:00
-- url     : https://prove2.me/theorems/cc3841ac-d28a-4ace-9eb0-0a53f0fcdfc1
-- title:
--   Depth Nonneg: hur Int finsupp Prod
-- statement:
--   The Depth Nonneg construction uses the hur Int finsupp Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthNonnegIntegralOperatorIntegralVectors.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthNonnegIntegralOperatorIntegralVectors.lean#L119-L121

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

theorem GlobalTheory.DepthNonneg.hurInt_finsuppProd {σ τ : Type} [Fintype τ] (a : σ → MvPowerSeries τ C)
    (ha : ∀ s, HurInt v (a s)) (d : σ →₀ ℕ) : HurInt v (d.prod fun s e => a s ^ e) := by sorry
