-- Prove2me | Theorems.hex_74.hex_9a.Thm_Formalism_MainNotions_S_Inh_unipotent_entry_condition_inv
-- name    : Formalism.MainNotions.S.Inh.unipotent_entry_condition_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:01.982216+00:00
-- url     : https://prove2.me/theorems/749a3b2f-28ce-5099-9441-ee96b805cd69
-- title:
--   Inh: unipotent entry condition inv
-- statement:
--   The Inh construction uses the unipotent entry condition inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1226-L1247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1226-L1247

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
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Inh.unipotent_entry_condition_inv (a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hba : b * a = 1)
    (ha : UnipotentEntryCondition k r a) : UnipotentEntryCondition k r b := by sorry
