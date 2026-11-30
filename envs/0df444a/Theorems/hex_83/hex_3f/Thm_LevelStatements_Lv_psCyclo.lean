-- Prove2me | Theorems.hex_83.hex_3f.Thm_LevelStatements_Lv_psCyclo
-- name    : LevelStatements.Lv.psCyclo
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:51:24.611066+00:00
-- url     : https://prove2.me/theorems/833ff1d1-022e-4d06-ba73-adcbb04029bb
-- title:
--   Lv: ps Cyclo
-- statement:
--   The Lv construction uses the ps Cyclo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PolynomialCoePowerSeriesEqAevalX.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PolynomialCoePowerSeriesEqAevalX.lean#L30-L41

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

theorem LevelStatements.Lv.psCyclo : PsCycloStatement := by sorry
