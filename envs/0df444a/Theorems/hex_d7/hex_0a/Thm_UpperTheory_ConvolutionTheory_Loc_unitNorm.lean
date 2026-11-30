-- Prove2me | Theorems.hex_d7.hex_0a.Thm_UpperTheory_ConvolutionTheory_Loc_unitNorm
-- name    : UpperTheory.ConvolutionTheory.Loc.unitNorm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:26:09.731695+00:00
-- url     : https://prove2.me/theorems/d70a97ca-cbfb-5ccb-9884-054b5368a0e7
-- title:
--   Loc: unit Norm
-- statement:
--   The Loc construction uses the unit Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/UnitNorm.lean#L106-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/UnitNorm.lean#L106-L213

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_9a.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_UnitNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
open scoped WithZeroTopology

theorem UpperTheory.ConvolutionTheory.Loc.unitNorm :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (σ : E ≃+* E) (q : ℕ), Unram σ q →
      ∀ u : E, valuation E u = 1 → σ u = u → ∃ w : E, valuation E w = 1 ∧ ∏ i ∈ Finset.range q, σ^[i] w = u := by sorry
