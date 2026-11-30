-- Prove2me | Theorems.hex_89.hex_aa.Thm_Formalism_MainNotions_S_Inh_radial_part_exists_iff_well_defined
-- name    : Formalism.MainNotions.S.Inh.radial_part_exists_iff_well_defined
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:37:46.994558+00:00
-- url     : https://prove2.me/theorems/89aa1b4a-d53c-54ab-a1ce-54220ddd753c
-- title:
--   Inh: radial part exists iff well defined
-- statement:
--   The Inh construction uses the radial part exists iff well defined property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L107-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L107-L120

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

theorem Formalism.MainNotions.S.Inh.radial_part_exists_iff_well_defined (L : Lev) : (∃ R, L.IsRadQQ R) ↔ RadialOperatorsWellDefinedOnGerms L := by sorry
