-- Prove2me | Theorems.hex_58.hex_3c.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_compact
-- name    : Formalism.MainNotions.S.Inh.unitary_stabilizer_compact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:05.507944+00:00
-- url     : https://prove2.me/theorems/583c79d4-038b-591a-bd29-d1a249aff0f1
-- title:
--   Inh: unitary stabilizer compact
-- statement:
--   The Inh construction uses the unitary stabilizer compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1107-L1129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1107-L1129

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

theorem Formalism.MainNotions.S.Inh.unitary_stabilizer_compact : IsCompact (UWset k r (bvec (wI k r (Fin.last k)))) := by sorry
