-- Prove2me | Theorems.hex_75.hex_92.Thm_GlobalTheory_TrivialValuationTest_premise_fails_of_empty
-- name    : GlobalTheory.TrivialValuationTest.premise_fails_of_empty
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:55:14.446375+00:00
-- url     : https://prove2.me/theorems/7592b51a-663a-57f4-a875-8b1d4677ff96
-- title:
--   Trivial Valuation Test: premise fails of empty
-- statement:
--   The Trivial Valuation Test construction uses the premise fails of empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L72-L77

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

theorem GlobalTheory.TrivialValuationTest.premise_fails_of_empty (hne : IntFrNe Xo c (algCls Xo c)) (ws : Fin 0 → Rul Xo c)
    (la : HeightOneSpectrum (𝓞 c.F)) : ¬ ∀ v ∈ valSet Xo c (algCls Xo c) la, ∃ i, v (ws i) ≠ ⊤ := by sorry
