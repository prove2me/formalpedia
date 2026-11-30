-- Prove2me | Theorems.hex_bc.hex_61.Thm_Formalism_MainNotions_S_Inh_highest_weight_rank_one
-- name    : Formalism.MainNotions.S.Inh.highest_weight_rank_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:08:25.712413+00:00
-- url     : https://prove2.me/theorems/bc6100d2-6793-5bc4-8fd2-a7dfd46de320
-- title:
--   Inh: highest weight rank one
-- statement:
--   The Inh construction uses the highest weight rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L420-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L420-L420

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

theorem Formalism.MainNotions.S.Inh.highest_weight_rank_one (m : ℕ) : HighestWeightRepExists (0 + 1) (fun _ => (m : ℝ)) := by sorry
