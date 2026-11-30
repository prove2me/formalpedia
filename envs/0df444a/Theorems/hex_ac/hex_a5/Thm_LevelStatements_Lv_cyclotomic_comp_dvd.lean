-- Prove2me | Theorems.hex_ac.hex_a5.Thm_LevelStatements_Lv_cyclotomic_comp_dvd
-- name    : LevelStatements.Lv.cyclotomic_comp_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:35:14.650034+00:00
-- url     : https://prove2.me/theorems/aca55207-6b66-4c87-9400-923884236ea1
-- title:
--   Lv: cyclotomic comp dvd
-- statement:
--   The Lv construction uses the cyclotomic comp dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/MapEvalRingHomOfPiFamily.lean#L56-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/MapEvalRingHomOfPiFamily.lean#L56-L73

import Definitions.hex_e2.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstantCoeffAeval
import Definitions.hex_23.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_CycloSimple
import Definitions.hex_54.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_CycloDist
import Definitions.hex_f7.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PiSeries
import Definitions.hex_0b.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_MapEvalRingHomOfPiFamily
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

theorem LevelStatements.Lv.cyclotomic_comp_dvd {LL : Type} [Field LL] (n : ℕ) (hn : 0 < n) (ζ₀ : LL)
    (hζ₀ : IsPrimitiveRoot ζ₀ n) (r : Polynomial LL)
    (hr : ∀ ζ, IsPrimitiveRoot ζ n → r.eval (ζ - 1) = 0) :
    (Polynomial.cyclotomic n LL).comp (Polynomial.X + 1) ∣ r := by sorry
