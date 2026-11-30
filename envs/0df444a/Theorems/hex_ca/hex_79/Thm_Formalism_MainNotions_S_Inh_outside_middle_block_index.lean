-- Prove2me | Theorems.hex_ca.hex_79.Thm_Formalism_MainNotions_S_Inh_outside_middle_block_index
-- name    : Formalism.MainNotions.S.Inh.outside_middle_block_index
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:29:55.61672+00:00
-- url     : https://prove2.me/theorems/ca79d720-d59a-4c49-bd09-7c8e9f3b7f90
-- title:
--   Inh: outside middle block index
-- statement:
--   The Inh construction uses the outside middle block index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L676-L679
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L676-L679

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

theorem Formalism.MainNotions.S.Inh.outside_middle_block_index (m : Fin (2 * r + k + 1)) (hm : m ∉ Set.range (wI k r)) : m.val < r ∨ r + k < m.val := by sorry
