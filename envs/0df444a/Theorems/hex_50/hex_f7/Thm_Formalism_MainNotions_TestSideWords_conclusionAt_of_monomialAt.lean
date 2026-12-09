-- Prove2me | Theorems.hex_50.hex_f7.Thm_Formalism_MainNotions_TestSideWords_conclusionAt_of_monomialAt
-- name    : Formalism.MainNotions.TestSideWords.conclusionAt_of_monomialAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:03:33.509098+00:00
-- url     : https://prove2.me/theorems/50f7d868-7ed4-5471-a967-ef4753d12365
-- title:
--   Test Side Words: conclusion At of monomial At
-- statement:
--   The Test Side Words construction uses the conclusion At of monomial At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Lemma5aMonomial.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Lemma5aMonomial.lean#L39-L45

import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
import Definitions.hex_61.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting

theorem Formalism.MainNotions.TestSideWords.conclusionAt_of_monomialAt (C CLa : ℝ) (h : Lemma5aMonomialAt C CLa) : Lemma5aAt C CLa := by sorry
