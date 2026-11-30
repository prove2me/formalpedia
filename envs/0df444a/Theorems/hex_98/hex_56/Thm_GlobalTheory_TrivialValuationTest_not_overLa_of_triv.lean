-- Prove2me | Theorems.hex_98.hex_56.Thm_GlobalTheory_TrivialValuationTest_not_overLa_of_triv
-- name    : GlobalTheory.TrivialValuationTest.not_overLa_of_triv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:42:01.06874+00:00
-- url     : https://prove2.me/theorems/9856465d-7dc3-5570-a977-88d8a3b6489e
-- title:
--   Trivial Valuation Test: not over La of triv
-- statement:
--   The Trivial Valuation Test construction uses the not over La of triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L33-L41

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

theorem GlobalTheory.TrivialValuationTest.not_overLa_of_triv {T : CDVR} {ι : c.F →+* T.Fr} {y : IntFr Xo c T ι} (h : trivCls Xo c T ι y)
    (la : HeightOneSpectrum (𝓞 c.F)) (e : ℕ) : ¬ OverLa la T.V ι e := by sorry
