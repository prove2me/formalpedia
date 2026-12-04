-- Prove2me | Theorems.hex_c5.hex_f8.Thm_PositivityTheory_Xgp_fib_stereo_map_stereo
-- name    : PositivityTheory.Xgp.fib_stereo.map_stereo
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:07:46.617214+00:00
-- url     : https://prove2.me/theorems/c5f8aa82-f57b-42db-90e0-f17191403f63
-- title:
--   fib stereo: map stereo
-- statement:
--   The fib stereo construction uses the map stereo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LintegralStereo.lean#L169-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LintegralStereo.lean#L169-L178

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

theorem PositivityTheory.Xgp.fib_stereo.map_stereo :
    (volume.withDensity fun a : ℂ => ENNReal.ofReal (wt a)).map nE =
      sphereMeasure.map (fun m : Sphere2 => (m : E3)) := by sorry
