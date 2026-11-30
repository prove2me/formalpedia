-- Prove2me | Theorems.hex_89.hex_6f.Thm_Formalism_MainNotions_LemmaBAlt_canonical_column_nonpositive
-- name    : Formalism.MainNotions.LemmaBAlt.canonical_column_nonpositive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:04:01.020051+00:00
-- url     : https://prove2.me/theorems/896fff91-3bcd-5e4a-be51-3c4e497de32a
-- title:
--   Lemma BAlt: canonical column nonpositive
-- statement:
--   The Lemma BAlt construction uses the canonical column nonpositive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L87-L91

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.canonical_column_nonpositive {N n : ℕ} {mu : Fin (N + 1) → Fin n → ℤ} (hd : Dominant (pEnd mu)) {c : ℤ} (hc : ¬ 1 ≤ c) :
    Ican mu c = univ.filter fun m => ¬ c ≤ pEnd mu m := by sorry
