-- Prove2me | Theorems.hex_94.hex_7d.Thm_Formalism_MainNotions_S_Inh_upper_block_of_blockW_eq
-- name    : Formalism.MainNotions.S.Inh.upper_block_of_blockW_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:09.95073+00:00
-- url     : https://prove2.me/theorems/947de078-acdc-5af9-a9c8-9f02cd4ad015
-- title:
--   Inh: upper block of block W eq
-- statement:
--   The Inh construction uses the upper block of block W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L254-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L254-L266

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

theorem Formalism.MainNotions.S.Inh.upper_block_of_blockW_eq (k0 r : ℕ) (h : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ) :
    upperBlockOfMatrix k0 r (Formalism.MainNotions.S.blockW (k0 + 1) r h) = h := by sorry
