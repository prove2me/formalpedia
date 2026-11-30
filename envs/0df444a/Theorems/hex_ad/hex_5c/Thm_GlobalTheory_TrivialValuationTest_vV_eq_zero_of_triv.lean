-- Prove2me | Theorems.hex_ad.hex_5c.Thm_GlobalTheory_TrivialValuationTest_vV_eq_zero_of_triv
-- name    : GlobalTheory.TrivialValuationTest.vV_eq_zero_of_triv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:56:16.914386+00:00
-- url     : https://prove2.me/theorems/ad5c12f8-ebd1-4e65-865b-8569ae116a46
-- title:
--   Trivial Valuation Test: v V eq zero of triv
-- statement:
--   The Trivial Valuation Test construction uses the v V eq zero of triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L28-L31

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

theorem GlobalTheory.TrivialValuationTest.vV_eq_zero_of_triv {T : CDVR} {ι : c.F →+* T.Fr} {y : IntFr Xo c T ι} (h : trivCls Xo c T ι y)
    {a : c.F} (ha : a ≠ 0) : vV T.V (ι a) = 0 := by sorry
