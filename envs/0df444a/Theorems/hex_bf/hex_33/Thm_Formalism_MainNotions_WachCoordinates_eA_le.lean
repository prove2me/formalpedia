-- Prove2me | Theorems.hex_bf.hex_33.Thm_Formalism_MainNotions_WachCoordinates_eA_le
-- name    : Formalism.MainNotions.WachCoordinates.eA_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:54:19.290257+00:00
-- url     : https://prove2.me/theorems/bf330952-4037-5953-bde0-12d4b712d3e8
-- title:
--   Wach Coordinates: e A le
-- statement:
--   The Wach Coordinates construction uses the e A le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BoundedNumeratorPowerSummability.lean#L505-L575
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BoundedNumeratorPowerSummability.lean#L505-L575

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

theorem Formalism.MainNotions.WachCoordinates.eA_le (C₁ : ℝ) (hC₁ : 0 ≤ C₁) (hE : ThmEBound C₁) (l : ℕ) (hlp : l.Prime) (hl : 11 ≤ l)
    (n : ℕ) [NeZero n] (j b w S η : ℕ) (typ : ZMod n → Bool) (sz : ZMod n → ℕ)
    (cuts : Finset (ZMod n)) (arcLen : ZMod n → ℕ) (H₁ H₂ : ZMod n → ℕ)
    (hg : gPar (w + S + η) S η ≤ hA b w S η sz)
    (hcuts : CutsOK n j (tyA b η typ sz) cuts arcLen) (hell : ellMax cuts arcLen ≤ 3 * j + 1)
    (hH : ∀ i, H₁ i ≤ 2 * hA b w S η sz ∧ H₂ i ≤ 2 * hA b w S η sz)
    (hHG : ∀ i, ¬ Thick b η sz i → H₁ i ≤ 2 * (w + S + η) ∧ H₂ i ≤ 2 * (w + S + η)) :
    (ePar l n j (gPar (w + S + η) S η) (hA b w S η sz) H₁ H₂ cuts arcLen : ℝ) ≤
      4 * C₁ * ((hCor b w S η sz : ℝ) / ((l : ℝ) - 1) ^ (j + 1) +
        (((w + S + η : ℕ) : ℝ) + 1) * ((j : ℝ) + 1) + Real.logb l (hCor b w S η sz : ℝ)) := by sorry
