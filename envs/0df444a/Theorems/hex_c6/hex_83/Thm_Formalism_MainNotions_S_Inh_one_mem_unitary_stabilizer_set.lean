-- Prove2me | Theorems.hex_c6.hex_83.Thm_Formalism_MainNotions_S_Inh_one_mem_unitary_stabilizer_set
-- name    : Formalism.MainNotions.S.Inh.one_mem_unitary_stabilizer_set
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:01:31.074317+00:00
-- url     : https://prove2.me/theorems/c683c0be-1eae-4e67-8e7f-af334f9ae647
-- title:
--   Inh: one mem unitary stabilizer set
-- statement:
--   The Inh construction uses the one mem unitary stabilizer set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L991-L992
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L991-L992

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
variable {k r}

theorem Formalism.MainNotions.S.Inh.one_mem_unitary_stabilizer_set (z : Fin (2 * r + k + 1) → ℂ) : (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) ∈ UWset k r z := by sorry
