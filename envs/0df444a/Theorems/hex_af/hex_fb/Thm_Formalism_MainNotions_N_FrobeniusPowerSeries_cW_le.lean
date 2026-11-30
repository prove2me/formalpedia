-- Prove2me | Theorems.hex_af.hex_fb.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_cW_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.cW_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:58:02.531603+00:00
-- url     : https://prove2.me/theorems/affb0544-e1d8-4251-97a1-c092eb007f6d
-- title:
--   Frobenius Power Series: c W le
-- statement:
--   The Frobenius Power Series construction uses the c W le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/TsumThree.lean#L82-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/TsumThree.lean#L82-L99

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.cW_le (l : ℕ) (hl : 11 ≤ l) (h η H : ℕ) (hη : η + 1 ≤ h) (hH : H ≤ h + η) :
    (cW l H : ℝ) ≤ 2 + Real.logb l (2 * (h : ℝ)) := by sorry
