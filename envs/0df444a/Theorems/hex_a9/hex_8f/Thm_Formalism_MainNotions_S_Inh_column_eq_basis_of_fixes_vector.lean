-- Prove2me | Theorems.hex_a9.hex_8f.Thm_Formalism_MainNotions_S_Inh_column_eq_basis_of_fixes_vector
-- name    : Formalism.MainNotions.S.Inh.column_eq_basis_of_fixes_vector
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:00:33.06427+00:00
-- url     : https://prove2.me/theorems/a98f08a3-04d3-41bb-9c8c-9a8e8d4fc855
-- title:
--   Inh: column eq basis of fixes vector
-- statement:
--   The Inh construction uses the column eq basis of fixes vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L719-L722
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L719-L722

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

theorem Formalism.MainNotions.S.Inh.column_eq_basis_of_fixes_vector {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (c : Fin n) (h : g *ᵥ bvec c = bvec c) (l : Fin n) :
    g l c = if l = c then 1 else 0 := by sorry
