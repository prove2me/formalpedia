-- Prove2me | Theorems.hex_c1.hex_c4.Thm_PositivityTheory_Xgp_fib_stereo_ht_image
-- name    : PositivityTheory.Xgp.fib_stereo.ht_image
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:07:51.199216+00:00
-- url     : https://prove2.me/theorems/c1c445d7-c564-4148-9005-2cb9b371cbaf
-- title:
--   fib stereo: ht image
-- statement:
--   The fib stereo construction uses the ht image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LintegralStereo.lean#L48-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LintegralStereo.lean#L48-L65

import Mathlib
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
import Definitions.hex_ba.hex_e0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LintegralStereo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_stereo
open MeasureTheory Set GroundTheory.Heights₂.Heights.FlagBundles
open scoped ENNReal NNReal
noncomputable section

theorem PositivityTheory.Xgp.fib_stereo.ht_image : ht '' Ioi 0 = Ioo (-1) 1 := by sorry
