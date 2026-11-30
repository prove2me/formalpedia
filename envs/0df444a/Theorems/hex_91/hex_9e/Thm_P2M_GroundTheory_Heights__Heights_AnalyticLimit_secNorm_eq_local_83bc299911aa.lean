-- Prove2me | Theorems.hex_91.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_secNorm_eq_local_83bc299911aa
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_secNorm_eq_local_83bc299911aa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:51.984056+00:00
-- url     : https://prove2.me/theorems/919e8df0-28ee-5194-b264-dd32a49d7dca
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit sec Norm eq local 83bc299911aa: P2 M Ground Theory Heights  Heights Analytic Limit sec Norm eq local 83bc299911aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit sec Norm eq local 83bc299911aa construction uses the P2 M Ground Theory Heights  Heights Analytic Limit sec Norm eq local 83bc299911aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L18-L20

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_secNorm_eq_local_83bc299911aa (hs : IsSection A L s) {x y : W} (hy : y ∈ L.U x) :
    secNorm L s y = ‖s x y‖ * Real.exp (-L.φ x y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«secNorm_eq_local» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_secNorm_eq_local_83bc299911aa
