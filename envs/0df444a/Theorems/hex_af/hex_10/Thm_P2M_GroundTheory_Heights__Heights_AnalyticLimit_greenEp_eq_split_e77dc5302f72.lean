-- Prove2me | Theorems.hex_af.hex_10.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_eq_split_e77dc5302f72
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_eq_split_e77dc5302f72
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:17:23.754478+00:00
-- url     : https://prove2.me/theorems/af100f93-2b81-562b-b16e-3ef9e1921948
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit green Ep eq split e77dc5302f72: P2 M Ground Theory Heights  Heights Analytic Limit green Ep eq split e77dc5302f72
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit green Ep eq split e77dc5302f72 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit green Ep eq split e77dc5302f72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L114-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L114-L123

import Mathlib
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_e9.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStepA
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
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsSNC mInt MIntegrable logNormSec)
noncomputable section
variable {e : ℕ} {W : Type} [TopologicalSpace W] {A : FinHolAtlas e W} {L : LocPot W}
  {s : W → W → ℂ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_eq_split_e77dc5302f72 {ε : ℝ} (hε : 0 < ε) {x : W} (hx : x ∉ secZero L s) :
    greenEp L s ε x = greenSplit L s ε x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«greenEp_eq_split» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_eq_split_e77dc5302f72
