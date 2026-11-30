-- Prove2me | Theorems.hex_cb.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isOpen_secOpen_5361407c75f5
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_isOpen_secOpen_5361407c75f5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:45.352147+00:00
-- url     : https://prove2.me/theorems/cb267f71-4d7a-553e-8292-f2e92a6b3402
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit is Open sec Open 5361407c75f5: P2 M Ground Theory Heights  Heights Analytic Limit is Open sec Open 5361407c75f5
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit is Open sec Open 5361407c75f5 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit is Open sec Open 5361407c75f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L45-L51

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_isOpen_secOpen_5361407c75f5 {A : FinHolAtlas D X} {L : LocPot X} {s : X → X → ℂ}
    (hL : IsPotential A L) (hs : IsSection A L s) : IsOpen (secOpen s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«isOpen_secOpen» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_isOpen_secOpen_5361407c75f5
