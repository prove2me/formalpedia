-- Prove2me | Theorems.hex_d7.hex_b2.Thm_Formalism_MainNotions_S_Inh_normSq_contDiff_smooth
-- name    : Formalism.MainNotions.S.Inh.normSq_contDiff_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:38.659433+00:00
-- url     : https://prove2.me/theorems/d7b2c858-086f-5c93-a5b3-850fc2539f61
-- title:
--   Inh: norm Sq cont Diff smooth
-- statement:
--   The Inh construction uses the norm Sq cont Diff smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L181-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L181-L185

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

theorem Formalism.MainNotions.S.Inh.normSq_contDiff_smooth : ContDiff ℝ ∞ (fun ζ : ℂ => Complex.normSq ζ) := by sorry
