-- Prove2me | Theorems.hex_79.hex_a1.Thm_Formalism_MainNotions_S_Inh_hyp_of_local_bessel
-- name    : Formalism.MainNotions.S.Inh.hyp_of_local_bessel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:08:31.991244+00:00
-- url     : https://prove2.me/theorems/79a19a49-0d68-5070-b564-af409fd73891
-- title:
--   Inh: hyp of local bessel
-- statement:
--   The Inh construction uses the hyp of local bessel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L871-L875
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L871-L875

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

theorem Formalism.MainNotions.S.Inh.hyp_of_local_bessel {k0 r : ℕ} (L : LocBessel (k0 + 1) r) (I : Set ℝ) (hint : ∀ i, ∃ m : ℤ, L.u i - L.u' i = m)
    (hI : Formalism.MainNotions.S.IsCutS L.u L.u' I) (hρ : ∃ ρ : Fin k0 → ℝ, Interlace L.u ρ ∧ Interlace L.u' ρ) :
    ∃ μsec, HypC (UnitaryLevelOperators.levOf L μsec) L.u L.u' I := by sorry
