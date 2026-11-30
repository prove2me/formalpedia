-- Prove2me | Theorems.hex_d0.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isAnalyticSubset_secZero_352041844e62
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_isAnalyticSubset_secZero_352041844e62
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:17:01.440256+00:00
-- url     : https://prove2.me/theorems/d02ef1d1-22b9-54aa-aa97-0ebc783758e0
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit is Analytic Subset sec Zero 352041844e62: P2 M Ground Theory Heights  Heights Analytic Limit is Analytic Subset sec Zero 352041844e62
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit is Analytic Subset sec Zero 352041844e62 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit is Analytic Subset sec Zero 352041844e62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L56-L65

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_isAnalyticSubset_secZero_352041844e62 (hs : IsSection A L s) : A.IsAnalyticSubset (secZero L s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«isAnalyticSubset_secZero» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_isAnalyticSubset_secZero_352041844e62
