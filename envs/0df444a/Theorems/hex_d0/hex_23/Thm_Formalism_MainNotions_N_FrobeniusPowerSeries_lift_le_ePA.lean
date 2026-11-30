-- Prove2me | Theorems.hex_d0.hex_23.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_lift_le_ePA
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.lift_le_ePA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:14:24.29115+00:00
-- url     : https://prove2.me/theorems/d023419d-d567-55bb-af59-61ee368d21bc
-- title:
--   Frobenius Power Series: lift le e PA
-- statement:
--   The Frobenius Power Series construction uses the lift le e PA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LiftLeEPA.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LiftLeEPA.lean#L9-L15

import Mathlib
import Definitions.hex_ee.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FinalStep0
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_cb.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftLeEPA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.lift_le_ePA (l : ℕ) [Fact l.Prime] (hl : 11 ≤ l) (h η H M : ℕ) (h1 : 1 ≤ h) (hη : 20 * η ≤ h)
    (hH : H ≤ h + η) (hM : M ≤ h) (jumps : Finset ℤ)
    (hj : ∀ u ∈ jumps, -(M : ℤ) ≤ u ∧ u ≤ h) :
    (Formalism.MainNotions.LiftingTheory.ePA l M H jumps : ℝ) ≤
      71 / 10 * (h : ℝ) / l + 71 / 10 + 2 * Real.logb l (2 * (h : ℝ)) := by sorry
