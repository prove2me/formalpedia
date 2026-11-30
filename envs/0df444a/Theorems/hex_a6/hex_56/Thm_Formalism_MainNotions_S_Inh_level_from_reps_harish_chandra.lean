-- Prove2me | Theorems.hex_a6.hex_56.Thm_Formalism_MainNotions_S_Inh_level_from_reps_harish_chandra
-- name    : Formalism.MainNotions.S.Inh.level_from_reps_harish_chandra
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:14:32.137846+00:00
-- url     : https://prove2.me/theorems/a656bb9b-b873-4250-8626-cb908c157989
-- title:
--   Inh: level from reps harish chandra
-- statement:
--   The Inh construction uses the level from reps harish chandra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L303-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L303-L306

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
variable (k0 r : ℕ) (Hp Hq : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [FiniteDimensional ℂ Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [FiniteDimensional ℂ Hq]
    (σ : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hp →L[ℂ] Hp))
    (σ' : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hq →L[ℂ] Hq))

theorem Formalism.MainNotions.S.Inh.level_from_reps_harish_chandra (u u' : Fin (k0 + 1) → ℝ) (h : Formalism.MainNotions.S.IsHCTypeU (k0 + 1) u σ)
    (h' : Formalism.MainNotions.S.IsHCTypeU (k0 + 1) u' σ') (hint : ∀ i, ∃ m : ℤ, u i - u' i = m) :
    (levelFromCompactRepresentations k0 r Hp Hq σ σ').HC u u' := by sorry
