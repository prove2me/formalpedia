-- Prove2me | Theorems.hex_cb.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_rSec_a27ba3e161e3
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_rSec_a27ba3e161e3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:20.810959+00:00
-- url     : https://prove2.me/theorems/cb5f7cdf-a3b9-5bc6-baba-225fa475df77
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit continuous On r Sec a27ba3e161e3: P2 M Ground Theory Heights  Heights Analytic Limit continuous On r Sec a27ba3e161e3
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit continuous On r Sec a27ba3e161e3 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit continuous On r Sec a27ba3e161e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L53-L57

import Mathlib
import Definitions.hex_8e.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailLog
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection logNormSec)
variable {D : ℕ} {X : Type*} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_rSec_a27ba3e161e3 {A : FinHolAtlas D X} {L : LocPot X} {s : X → X → ℂ}
    (hL : IsPotential A L) (hs : IsSection A L s) : ContinuousOn (rSec L s) (secOpen s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«continuousOn_rSec» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_rSec_a27ba3e161e3
