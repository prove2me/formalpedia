-- Prove2me | Theorems.hex_bf.hex_28.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_normSec_eventuallyEq_d5fd1995586b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_normSec_eventuallyEq_d5fd1995586b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:03.206716+00:00
-- url     : https://prove2.me/theorems/bf283ff5-6b0e-5841-ba14-1fef474a6402
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit norm Sec eventually Eq d5fd1995586b: P2 M Ground Theory Heights  Heights Analytic Limit norm Sec eventually Eq d5fd1995586b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit norm Sec eventually Eq d5fd1995586b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit norm Sec eventually Eq d5fd1995586b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L27-L31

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_normSec_eventuallyEq_d5fd1995586b {A : FinHolAtlas D X} {L : LocPot X} {s : X → X → ℂ}
    (hs : IsSection A L s) (y : X) :
    (fun z => ‖s z z‖ * Real.exp (-L.φ z z)) =ᶠ[𝓝 y] fun z => ‖s y z‖ * Real.exp (-L.φ y z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«normSec_eventuallyEq» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_normSec_eventuallyEq_d5fd1995586b
