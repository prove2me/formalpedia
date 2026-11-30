-- Prove2me | Theorems.hex_63.hex_da.Thm_LevelStatements_Lv_expRescale_coeff
-- name    : LevelStatements.Lv.expRescale_coeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:37:34.60328+00:00
-- url     : https://prove2.me/theorems/63da082f-8c66-4a43-959d-aa7641b78b62
-- title:
--   Lv: exp Rescale coeff
-- statement:
--   The Lv construction uses the exp Rescale coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/ExpRescaleCoeff.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/ExpRescaleCoeff.lean#L9-L25

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_18.hex_f7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ExpRescaleCoeff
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

theorem LevelStatements.Lv.expRescale_coeff (S : Type) [CommRing S] [Algebra ℚ S] (E : PowerSeries S)
    (h0 : constantCoeff E = 1) (hd : derivative S E = E) (n : ℕ) :
    coeff n E = algebraMap ℚ S (1 / (n.factorial : ℚ)) := by sorry
