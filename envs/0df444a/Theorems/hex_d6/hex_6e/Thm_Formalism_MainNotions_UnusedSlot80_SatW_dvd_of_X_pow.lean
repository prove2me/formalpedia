-- Prove2me | Theorems.hex_d6.hex_6e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_dvd_of_X_pow
-- name    : Formalism.MainNotions.UnusedSlot80.SatW.dvd_of_X_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:53:08.971142+00:00
-- url     : https://prove2.me/theorems/d66ee115-29c7-5f75-8eec-817cea9fb9a3
-- title:
--   Sat W: dvd of X pow
-- statement:
--   The Sat W construction uses the dvd of X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L70-L80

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

theorem Formalism.MainNotions.UnusedSlot80.SatW.dvd_of_X_pow {p : ℕ} {m : ℕ} {a c : LetA O n}
    (h : ((p : ℕ) : LetA O n) * c = letπ ^ m * a) : ∃ a' : LetA O n, a = ((p : ℕ) : LetA O n) * a' := by sorry
