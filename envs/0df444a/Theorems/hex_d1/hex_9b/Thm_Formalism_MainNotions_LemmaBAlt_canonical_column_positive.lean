-- Prove2me | Theorems.hex_d1.hex_9b.Thm_Formalism_MainNotions_LemmaBAlt_canonical_column_positive
-- name    : Formalism.MainNotions.LemmaBAlt.canonical_column_positive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:54:00.334755+00:00
-- url     : https://prove2.me/theorems/d19b0c33-5331-40fe-b8c4-0078342dbb57
-- title:
--   Lemma BAlt: canonical column positive
-- statement:
--   The Lemma BAlt construction uses the canonical column positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L82-L85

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

theorem Formalism.MainNotions.LemmaBAlt.canonical_column_positive {N n : ℕ} {mu : Fin (N + 1) → Fin n → ℤ} (hd : Dominant (pEnd mu)) {c : ℤ} (hc : 1 ≤ c) :
    Ican mu c = univ.filter fun m => c ≤ pEnd mu m := by sorry
