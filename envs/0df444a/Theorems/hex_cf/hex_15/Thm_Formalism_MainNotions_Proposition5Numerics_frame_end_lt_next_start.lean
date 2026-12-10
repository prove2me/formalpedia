-- Prove2me | Theorems.hex_cf.hex_15.Thm_Formalism_MainNotions_Proposition5Numerics_frame_end_lt_next_start
-- name    : Formalism.MainNotions.Proposition5Numerics.frame_end_lt_next_start
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:43:04.957478+00:00
-- url     : https://prove2.me/theorems/cf15794a-15a3-5764-9c89-01d4d282007a
-- title:
--   Proposition5 Numerics: frame end lt next start
-- statement:
--   The Proposition5 Numerics construction uses the frame end lt next start property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValuationOneEqZero.lean#L71-L73

import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) {L₁ N₁ : ℕ}
variable {Fr}

theorem Formalism.MainNotions.Proposition5Numerics.frame_end_lt_next_start (hV : Fr.Valid L₁ N₁) (j : ℤ) : Fr.fr (j - 1) (r - 1) < Fr.fr j 0 := by sorry
