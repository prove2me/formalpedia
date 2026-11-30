-- Prove2me | Theorems.hex_b6.hex_8e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_dvd_of_UPi
-- name    : Formalism.MainNotions.UnusedSlot80.SatW.dvd_of_UPi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:38:46.886049+00:00
-- url     : https://prove2.me/theorems/b68ef7cf-91ec-4583-8272-62c3708d8694
-- title:
--   Sat W: dvd of UPi
-- statement:
--   The Sat W construction uses the dvd of UPi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L82-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L82-L103

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] {n : ℕ}

theorem Formalism.MainNotions.UnusedSlot80.SatW.dvd_of_UPi {p : ℕ} (hO : ∀ c : O, ((p : ℕ) : O) * c = 0 → c = 0) {g : LetA O n}
    (hg : UPi p g) (k : ℕ) : ∀ (a c : LetA O n), ((p : ℕ) : LetA O n) ^ k * c = g * a →
      ∃ a' : LetA O n, a = ((p : ℕ) : LetA O n) ^ k * a' := by sorry
