-- Prove2me | Theorems.hex_71.hex_74.Thm_Formalism_MainNotions_S_Inh_germ_radial_part_eq_of_local_picture
-- name    : Formalism.MainNotions.S.Inh.germ_radial_part_eq_of_local_picture
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:57:01.876851+00:00
-- url     : https://prove2.me/theorems/71745f59-487c-54b8-a9ee-2f01b65f21bd
-- title:
--   Inh: germ radial part eq of local picture
-- statement:
--   The Inh construction uses the germ radial part eq of local picture property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L80-L89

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

theorem Formalism.MainNotions.S.Inh.germ_radial_part_eq_of_local_picture (L : Lev) (hw : RadialOperatorsWellDefinedOnGerms L) (Y : ℂ) (a b : Fin 2) (φ : L.PF) (x : Fin (L.r + 1) → ℂ)
    (J : L.GF) (hJ : J ∈ L.KKop) (U : Set (Fin (L.r + 1) → ℂ)) (hU : IsOpen U) (hx : x ∈ U) (hUB : U ⊆ L.BD)
    (hφ : ∀ y ∈ U, φ y = L.B J y) : germRadialPart L Y a b φ x = L.B (L.QQ Y a b J) x := by sorry
