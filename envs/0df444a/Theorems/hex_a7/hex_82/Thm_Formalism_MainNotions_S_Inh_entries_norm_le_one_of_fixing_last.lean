-- Prove2me | Theorems.hex_a7.hex_82.Thm_Formalism_MainNotions_S_Inh_entries_norm_le_one_of_fixing_last
-- name    : Formalism.MainNotions.S.Inh.entries_norm_le_one_of_fixing_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:37:42.414502+00:00
-- url     : https://prove2.me/theorems/a782eef8-fc9b-5849-8aca-b81ca5f5da11
-- title:
--   Inh: entries norm le one of fixing last
-- statement:
--   The Inh construction uses the entries norm le one of fixing last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1060-L1105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1060-L1105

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

theorem Formalism.MainNotions.S.Inh.entries_norm_le_one_of_fixing_last (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hA : Aᴴ * Hb k * A = Hb k)
    (hcol : ∀ l, A l (Fin.last k) = if l = Fin.last k then 1 else 0) (d c : Fin (k + 1)) : ‖A d c‖ ≤ 1 := by sorry
