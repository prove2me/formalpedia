-- Prove2me | Theorems.hex_ca.hex_40.Thm_Formalism_MainNotions_S_Inh_character_power_is_hc_type_U1
-- name    : Formalism.MainNotions.S.Inh.character_power_is_hc_type_U1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:02:45.964245+00:00
-- url     : https://prove2.me/theorems/ca40bb7a-5870-4c12-a44e-45af5ae15091
-- title:
--   Inh: character power is hc type U1
-- statement:
--   The Inh construction uses the character power is hc type U1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L336-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L336-L397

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

theorem Formalism.MainNotions.S.Inh.character_power_is_hc_type_U1 (m : ℕ) : Formalism.MainNotions.S.IsHCTypeU (0 + 1) (fun _ => (m : ℝ)) (powerCharacterU1 m) := by sorry
