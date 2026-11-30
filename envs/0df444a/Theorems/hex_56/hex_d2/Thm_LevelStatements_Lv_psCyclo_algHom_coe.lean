-- Prove2me | Theorems.hex_56.hex_d2.Thm_LevelStatements_Lv_psCyclo_algHom_coe
-- name    : LevelStatements.Lv.psCyclo_algHom_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:51:45.708503+00:00
-- url     : https://prove2.me/theorems/56d2036c-ce6f-4bcc-a3fc-8e9e0696e2ba
-- title:
--   Lv: ps Cyclo alg Hom coe
-- statement:
--   The Lv construction uses the ps Cyclo alg Hom coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PolynomialCoePowerSeriesEqAevalX.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PolynomialCoePowerSeriesEqAevalX.lean#L14-L17

import Definitions.hex_95.hex_23.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCycloStatement
import Definitions.hex_82.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PolynomialCoePowerSeriesEqAevalX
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

theorem LevelStatements.Lv.psCyclo_algHom_coe {O : Type*} [CommRing O] (φ : PowerSeries O →ₐ[O] PowerSeries O)
    (P : Polynomial O) : φ (P : PowerSeries O) = Polynomial.aeval (φ X) P := by sorry
