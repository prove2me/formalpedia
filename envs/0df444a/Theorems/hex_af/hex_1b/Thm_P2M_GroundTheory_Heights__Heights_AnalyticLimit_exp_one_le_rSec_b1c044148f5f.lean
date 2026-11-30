-- Prove2me | Theorems.hex_af.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_exp_one_le_rSec_b1c044148f5f
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_exp_one_le_rSec_b1c044148f5f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:20.801131+00:00
-- url     : https://prove2.me/theorems/af1b79f3-a943-5851-a9ac-0d59b2ad1a4b
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit exp one le r Sec b1c044148f5f: P2 M Ground Theory Heights  Heights Analytic Limit exp one le r Sec b1c044148f5f
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit exp one le r Sec b1c044148f5f construction uses the P2 M Ground Theory Heights  Heights Analytic Limit exp one le r Sec b1c044148f5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETailLog.lean#L59-L64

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_exp_one_le_rSec_b1c044148f5f {L : LocPot X} {s : X → X → ℂ}
    (hle : ∀ y, ‖s y y‖ * Real.exp (-L.φ y y) ≤ 1) (y : X) : Real.exp 1 ≤ rSec L s y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«exp_one_le_rSec» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_exp_one_le_rSec_b1c044148f5f
