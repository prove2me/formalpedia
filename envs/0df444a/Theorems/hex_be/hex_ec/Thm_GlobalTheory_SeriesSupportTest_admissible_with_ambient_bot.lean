-- Prove2me | Theorems.hex_be.hex_ec.Thm_GlobalTheory_SeriesSupportTest_admissible_with_ambient_bot
-- name    : GlobalTheory.SeriesSupportTest.admissible_with_ambient_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:59:58.798805+00:00
-- url     : https://prove2.me/theorems/beece928-bf20-5fee-b043-88aa2373cc14
-- title:
--   Series Support Test: admissible with ambient bot
-- statement:
--   The Series Support Test construction uses the admissible with ambient bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotAdmissibleWithAmbientTop.lean#L469-L475
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotAdmissibleWithAmbientTop.lean#L469-L475

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotFiniteIntegralClosure
import Definitions.hex_b9.hex_97.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotAdmissibleWithAmbientTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesSupportTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial

theorem GlobalTheory.SeriesSupportTest.admissible_with_ambient_bot (D : D7) (h : adm3 D) : adm3 (GlobalTheory.GoodProjectorTest.withAmb D fun _ _ => ⊥) := by sorry
