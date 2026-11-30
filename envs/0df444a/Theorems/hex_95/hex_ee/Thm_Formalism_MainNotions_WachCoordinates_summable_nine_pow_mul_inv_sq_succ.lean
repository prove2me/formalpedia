-- Prove2me | Theorems.hex_95.hex_ee.Thm_Formalism_MainNotions_WachCoordinates_summable_nine_pow_mul_inv_sq_succ
-- name    : Formalism.MainNotions.WachCoordinates.summable_nine_pow_mul_inv_sq_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:57:43.34871+00:00
-- url     : https://prove2.me/theorems/95ee173c-2ccd-59ff-8a18-44f31d5107d5
-- title:
--   Wach Coordinates: summable nine pow mul inv sq succ
-- statement:
--   The Wach Coordinates construction uses the summable nine pow mul inv sq succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BoundedNumeratorPowerSummability.lean#L81-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BoundedNumeratorPowerSummability.lean#L81-L98

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates

theorem Formalism.MainNotions.WachCoordinates.summable_nine_pow_mul_inv_sq_succ (l : ℕ) (hl : 3 ≤ l) (n : ℕ) (H : ZMod n → ℕ) (h : ℕ) (c : ZMod n) (K : ℝ)
    (hK : 0 ≤ K) (hH : ∀ x, H x ≤ 2 * h) :
    Summable fun a : ℕ => ((H (c + ((a + 1 : ℕ) : ZMod n)) : ℝ) + K + 3) / ((l : ℝ) - 1) ^ a := by sorry
