-- Prove2me | Theorems.hex_69.hex_93.Thm_Formalism_MainNotions_S_Inh_radial_part_exists_of_trivial_hom
-- name    : Formalism.MainNotions.S.Inh.radial_part_exists_of_trivial_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:12:08.387748+00:00
-- url     : https://prove2.me/theorems/6993f45b-7c55-4255-ab98-bba10314e933
-- title:
--   Inh: radial part exists of trivial hom
-- statement:
--   The Inh construction uses the radial part exists of trivial hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L122-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L122-L123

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

theorem Formalism.MainNotions.S.Inh.radial_part_exists_of_trivial_hom (L : Lev) [Subsingleton L.Hom] : ∃ R, L.IsRadQQ R := by sorry
