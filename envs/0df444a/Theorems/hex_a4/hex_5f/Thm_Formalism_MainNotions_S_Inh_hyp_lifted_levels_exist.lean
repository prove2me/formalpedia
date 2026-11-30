-- Prove2me | Theorems.hex_a4.hex_5f.Thm_Formalism_MainNotions_S_Inh_hyp_lifted_levels_exist
-- name    : Formalism.MainNotions.S.Inh.hyp_lifted_levels_exist
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:08:34.696795+00:00
-- url     : https://prove2.me/theorems/a45f80f6-79c5-53b5-a3b2-ffd856c114a3
-- title:
--   Inh: hyp lifted levels exist
-- statement:
--   The Inh construction uses the hyp lifted levels exist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L543-L548
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L543-L548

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

theorem Formalism.MainNotions.S.Inh.hyp_lifted_levels_exist (r : ℕ) : ∃ (L : Lev) (pb : Mat L.k0 (L.r + 1) → (L.Wp →L[ℂ] L.Wp))
    (pb' : Mat L.k0 (L.r + 1) → (L.Wq →L[ℂ] L.Wq)) (u u' : Fin (L.k0 + 1) → ℝ) (I : Set ℝ),
    L.r = r ∧ L.Std ∧ L.Compat pb pb' ∧ HypC (L.up pb pb') u u' I := by sorry
