-- Prove2me | Theorems.hex_81.hex_b8.Thm_GlobalTheory_TrivialValuationTest_trivCls_powerSeries
-- name    : GlobalTheory.TrivialValuationTest.trivCls_powerSeries
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:30.246814+00:00
-- url     : https://prove2.me/theorems/81b88885-a654-44fd-bbc1-29e4e2d59b7e
-- title:
--   Trivial Valuation Test: triv Cls power Series
-- statement:
--   The Trivial Valuation Test construction uses the triv Cls power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L89-L92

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

theorem GlobalTheory.TrivialValuationTest.trivCls_powerSeries
    (y : IntFr Xo c (powerSeriesCDVR c.F)
      ((algebraMap (PowerSeries c.F) (FractionRing (PowerSeries c.F))).comp PowerSeries.C)) :
    trivCls Xo c _ _ y := by sorry
