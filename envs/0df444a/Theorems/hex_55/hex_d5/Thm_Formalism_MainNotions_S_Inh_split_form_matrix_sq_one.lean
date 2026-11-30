-- Prove2me | Theorems.hex_55.hex_d5.Thm_Formalism_MainNotions_S_Inh_split_form_matrix_sq_one
-- name    : Formalism.MainNotions.S.Inh.split_form_matrix_sq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:58:35.582992+00:00
-- url     : https://prove2.me/theorems/55d575f4-0ac2-593d-badd-4502efaea355
-- title:
--   Inh: split form matrix sq one
-- statement:
--   The Inh construction uses the split form matrix sq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L970-L987
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L970-L987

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
variable (k r : ℕ)

theorem Formalism.MainNotions.S.Inh.split_form_matrix_sq_one : Hpk k r * Hpk k r = 1 := by sorry
