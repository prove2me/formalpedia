-- Prove2me | Theorems.hex_ca.hex_4d.Thm_Formalism_MainNotions_S_Inh_hermitian_form_dual_basis_row
-- name    : Formalism.MainNotions.S.Inh.hermitian_form_dual_basis_row
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:57:59.672091+00:00
-- url     : https://prove2.me/theorems/ca4d2b17-003a-5130-8325-7747a7cbeaea
-- title:
--   Inh: hermitian form dual basis row
-- statement:
--   The Inh construction uses the hermitian form dual basis row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L681-L685
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L681-L685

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

theorem Formalism.MainNotions.S.Inh.hermitian_form_dual_basis_row (a : Fin r) (m : Fin (2 * r + k + 1)) : Hpk k r (esI k r a) m = if m = eI k r a then 1 else 0 := by sorry
