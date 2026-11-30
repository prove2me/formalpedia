-- Prove2me | Theorems.hex_69.hex_7d.Thm_LevelStatements_Lv_psCoprime_dvdSub
-- name    : LevelStatements.Lv.psCoprime_dvdSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:49:22.144286+00:00
-- url     : https://prove2.me/theorems/697d195b-d6d1-59ae-8c29-90530bc14ea1
-- title:
--   Lv: ps Coprime dvd Sub
-- statement:
--   The Lv construction uses the ps Coprime dvd Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PsCoprimeDvdSub.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PsCoprimeDvdSub.lean#L18-L27

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_39.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCoprimeDvdSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries IsLocalRing

theorem LevelStatements.Lv.psCoprime_dvdSub {O : Type} [CommRing O] (l : ℕ) (φ : PowerSeries O →ₐ[O] PowerSeries O)
    (h : (X * (X + C (l : O)) : PowerSeries O) ∣ φ X) (a : PowerSeries O) :
    (X * (X + C (l : O)) : PowerSeries O) ∣ φ a - C (constantCoeff a) := by sorry
