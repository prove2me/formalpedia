-- Prove2me | Theorems.hex_93.hex_aa.Thm_GlobalTheory_RunNuTest_fdiv_toNat
-- name    : GlobalTheory.RunNuTest.fdiv_toNat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:56:10.111364+00:00
-- url     : https://prove2.me/theorems/93aa3e0d-43ea-5a9b-baf2-00f342ce5b2c
-- title:
--   Run Nu Test: fdiv to Nat
-- statement:
--   The Run Nu Test construction uses the fdiv to Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NusOffLevel.lean#L94-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NusOffLevel.lean#L94-L97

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
variable {D : D7} {j : ℕ}

theorem GlobalTheory.RunNuTest.fdiv_toNat (x : ℤ) (n : ℕ) (hx : 0 ≤ x) : (((Int.fdiv x n).toNat : ℕ) : ℤ) = Int.fdiv x n := by sorry
