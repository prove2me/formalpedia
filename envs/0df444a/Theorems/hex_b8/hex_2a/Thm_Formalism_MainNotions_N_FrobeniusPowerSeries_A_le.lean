-- Prove2me | Theorems.hex_b8.hex_2a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_A_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.A_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:33:51.831509+00:00
-- url     : https://prove2.me/theorems/b82a1e49-5909-455d-8486-9c1378b0402c
-- title:
--   Frobenius Power Series: A le
-- statement:
--   The Frobenius Power Series construction uses the A le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/TsumThree.lean#L341-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/TsumThree.lean#L341-L351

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.A_le (l : ℕ) (hl : 11 ≤ l) (h η H : ℕ) (hH : H ≤ h + η) (A : ℝ)
    (hA : A ≤ (H : ℝ) / ((l : ℝ) - 1) + 1) :
    A ≤ ((h : ℝ) + η) / ((l : ℝ) - 1) + 1 := by sorry
