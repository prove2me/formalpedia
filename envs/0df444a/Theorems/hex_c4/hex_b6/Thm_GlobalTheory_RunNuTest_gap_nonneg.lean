-- Prove2me | Theorems.hex_c4.hex_b6.Thm_GlobalTheory_RunNuTest_gap_nonneg
-- name    : GlobalTheory.RunNuTest.gap_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:33:12.17429+00:00
-- url     : https://prove2.me/theorems/c4b60d16-9158-5113-9240-e6812ad2351c
-- title:
--   Run Nu Test: gap nonneg
-- statement:
--   The Run Nu Test construction uses the gap nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NusOffLevel.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NusOffLevel.lean#L26-L31

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_68.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_WindowsAllowOffCentre
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunNuTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Cons NumberField IsDedekindDomain

theorem GlobalTheory.RunNuTest.gap_nonneg {p : ℕ} {l : Fin p → ℕ} (h : Antitone l) (i : Fin p) : 0 ≤ WeightAlgebra.gapZ l i := by sorry
