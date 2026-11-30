-- Prove2me | Theorems.hex_7d.hex_eb.Thm_Formalism_MainNotions_S_Inh_unipotent_entry_condition_mul
-- name    : Formalism.MainNotions.S.Inh.unipotent_entry_condition_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:03.413137+00:00
-- url     : https://prove2.me/theorems/7deb5d9f-4a74-5513-ab26-a1b3714a6142
-- title:
--   Inh: unipotent entry condition mul
-- statement:
--   The Inh construction uses the unipotent entry condition mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1210-L1224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1210-L1224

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

theorem Formalism.MainNotions.S.Inh.unipotent_entry_condition_mul (a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (ha : UnipotentEntryCondition k r a)
    (hb : UnipotentEntryCondition k r b) : UnipotentEntryCondition k r (a * b) := by sorry
