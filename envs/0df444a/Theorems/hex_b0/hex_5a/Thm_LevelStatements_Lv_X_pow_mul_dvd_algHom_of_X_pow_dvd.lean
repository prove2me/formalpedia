-- Prove2me | Theorems.hex_b0.hex_5a.Thm_LevelStatements_Lv_X_pow_mul_dvd_algHom_of_X_pow_dvd
-- name    : LevelStatements.Lv.X_pow_mul_dvd_algHom_of_X_pow_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:31:17.241544+00:00
-- url     : https://prove2.me/theorems/b05a7cfb-c505-4f38-bcef-02ab626816ba
-- title:
--   Lv: X pow mul dvd alg Hom of X pow dvd
-- statement:
--   The Lv construction uses the X pow mul dvd alg Hom of X pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EqZeroOfBlockSumEqZero.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EqZeroOfBlockSumEqZero.lean#L43-L48

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_4d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero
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
open PowerSeries
variable {O : Type} [CommRing O]

theorem LevelStatements.Lv.X_pow_mul_dvd_algHom_of_X_pow_dvd {ι : PowerSeries O →ₐ[O] PowerSeries O} {m : ℕ} {w : PowerSeries O}
    (hX : ι X = w * X ^ m) (J : ℕ) (b : PowerSeries O) (hb : X ^ J ∣ b) : X ^ (m * J) ∣ ι b := by sorry
