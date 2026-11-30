-- Prove2me | Theorems.hex_b1.hex_7a.Thm_Formalism_MainNotions_S_Inh_idempotent_connection_algebra
-- name    : Formalism.MainNotions.S.Inh.idempotent_connection_algebra
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:37:35.609582+00:00
-- url     : https://prove2.me/theorems/b17a2df5-7e2c-587d-85eb-d2f042fb6015
-- title:
--   Inh: idempotent connection algebra
-- statement:
--   The Inh construction uses the idempotent connection algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L600-L632
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L600-L632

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

theorem Formalism.MainNotions.S.Inh.idempotent_connection_algebra {A : Type*} [Ring A] (P D a h : A) (hP : P * P = P) (hD : D = D * P + P * D)
    (hh : h = P * a * P + P * D * (1 - P) - (1 - P) * D * P) :
    D + h * P = P * h ∧ (1 - P) * h * (1 - P) = 0 ∧ P * h * P = P * a * P := by sorry
