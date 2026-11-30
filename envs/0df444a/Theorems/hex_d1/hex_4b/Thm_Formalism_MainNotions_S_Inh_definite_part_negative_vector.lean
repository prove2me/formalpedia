-- Prove2me | Theorems.hex_d1.hex_4b.Thm_Formalism_MainNotions_S_Inh_definite_part_negative_vector
-- name    : Formalism.MainNotions.S.Inh.definite_part_negative_vector
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:56:59.044106+00:00
-- url     : https://prove2.me/theorems/d14bd549-67cd-5660-b759-5044000a600d
-- title:
--   Inh: definite part negative vector
-- statement:
--   The Inh construction uses the definite part negative vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L144-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L144-L148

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

theorem Formalism.MainNotions.S.Inh.definite_part_negative_vector (k0 r : ℕ) : wbPart (k0 + 1) r (negativeBasisVector k0 r) = bvec (Fin.last (k0 + 1)) := by sorry
