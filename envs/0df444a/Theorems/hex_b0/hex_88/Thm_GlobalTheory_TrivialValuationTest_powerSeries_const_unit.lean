-- Prove2me | Theorems.hex_b0.hex_88.Thm_GlobalTheory_TrivialValuationTest_powerSeries_const_unit
-- name    : GlobalTheory.TrivialValuationTest.powerSeries_const_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:53:44.859625+00:00
-- url     : https://prove2.me/theorems/b088ca0b-0f24-555c-b16e-14ddfc113880
-- title:
--   Trivial Valuation Test: power Series const unit
-- statement:
--   The Trivial Valuation Test construction uses the power Series const unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L79-L82

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrivialValuationTest
open Formalism.L2.Pj Formalism.L2.PjFree NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.TrivialValuationTest.powerSeries_const_unit (K : Type) [Field K] (a : K) (ha : a ≠ 0) :
    ∃ u : (PowerSeries K)ˣ, algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) u =
      ((algebraMap (PowerSeries K) (FractionRing (PowerSeries K))).comp PowerSeries.C) a := by sorry
