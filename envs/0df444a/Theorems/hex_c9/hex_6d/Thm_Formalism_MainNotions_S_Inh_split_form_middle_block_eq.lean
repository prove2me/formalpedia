-- Prove2me | Theorems.hex_c9.hex_6d.Thm_Formalism_MainNotions_S_Inh_split_form_middle_block_eq
-- name    : Formalism.MainNotions.S.Inh.split_form_middle_block_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:09:36.164964+00:00
-- url     : https://prove2.me/theorems/c96d75fd-a6f7-476c-9948-8a71a3b953b0
-- title:
--   Inh: split form middle block eq
-- statement:
--   The Inh construction uses the split form middle block eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L693-L710
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L693-L710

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

theorem Formalism.MainNotions.S.Inh.split_form_middle_block_eq (i j : Fin (k + 1)) : Hpk k r (wI k r i) (wI k r j) = Hb k i j := by sorry
