-- Prove2me | Theorems.hex_a5.hex_cd.Thm_Formalism_MainNotions_S_Inh_big_cell_section_negative_vector
-- name    : Formalism.MainNotions.S.Inh.big_cell_section_negative_vector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:13:45.063439+00:00
-- url     : https://prove2.me/theorems/a5cd4e4f-7c0e-4b42-ad61-f2bda9798176
-- title:
--   Inh: big cell section negative vector
-- statement:
--   The Inh construction uses the big cell section negative vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L219-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L219-L249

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

theorem Formalism.MainNotions.S.Inh.big_cell_section_negative_vector (k0 r : ℕ) : IsSection (k0 + 1) r (negativeBasisVector k0 r) (negativeBasisVector k0 r) (bigCellSectionMatrix k0) := by sorry
