-- Prove2me | Theorems.hex_54.hex_91.Thm_Formalism_MainNotions_S_Inh_hyp_level_of_highest_weight
-- name    : Formalism.MainNotions.S.Inh.hyp_level_of_highest_weight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:37:50.873466+00:00
-- url     : https://prove2.me/theorems/5491267b-e4be-54c4-af9d-ad922fd053bd
-- title:
--   Inh: hyp level of highest weight
-- statement:
--   The Inh construction uses the hyp level of highest weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L422-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L422-L431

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

theorem Formalism.MainNotions.S.Inh.hyp_level_of_highest_weight (k0 r : ℕ) (u u' : Fin (k0 + 1) → ℝ) (I : Set ℝ) (h : HighestWeightRepExists (k0 + 1) u)
    (h' : HighestWeightRepExists (k0 + 1) u') (hint : ∀ i, ∃ m : ℤ, u i - u' i = m) (hI : Formalism.MainNotions.S.IsCutS u u' I)
    (hρ : ∃ ρ : Fin k0 → ℝ, Interlace u ρ ∧ Interlace u' ρ) :
    ∃ (L : Lev) (hk : L.k0 = k0), L.r = r ∧
      HypC L (fun i => u (Fin.cast (by rw [hk]) i)) (fun i => u' (Fin.cast (by rw [hk]) i)) I := by sorry
