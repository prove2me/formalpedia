-- Prove2me | Theorems.hex_ca.hex_8d.Thm_Formalism_MainNotions_S_Inh_size_condition_exists
-- name    : Formalism.MainNotions.S.Inh.size_condition_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:44:29.768693+00:00
-- url     : https://prove2.me/theorems/ca8d29df-3f2f-55a4-b85f-f2c0d6160e05
-- title:
--   Inh: size condition exists
-- statement:
--   The Inh construction uses the size condition exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L54-L57

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.S.Inh.size_condition_exists (C : ℝ) (L : Lev) (N : ℕ) : ∃ (A : ℝ) (mm : ℕ), Big C L N A mm := by sorry
