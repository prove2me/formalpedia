-- Prove2me | Theorems.hex_a1.hex_02.Thm_GlobalTheory_GoodProjectorTest_not_finite_integralClosure
-- name    : GlobalTheory.GoodProjectorTest.not_finite_integralClosure
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:41:08.029179+00:00
-- url     : https://prove2.me/theorems/a102b5b5-c52d-5c1c-98d9-963b134c7255
-- title:
--   Good Projector Test: not finite integral Closure
-- statement:
--   The Good Projector Test construction uses the not finite integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotFiniteIntegralClosure.lean#L51-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotFiniteIntegralClosure.lean#L51-L76

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotFiniteIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodProjectorTest
open Formalism.BasicNotions Formalism.MainNotions

theorem GlobalTheory.GoodProjectorTest.not_finite_integralClosure : ¬ Module.Finite ℤ (integralClosure ℤ ℂ) := by sorry
