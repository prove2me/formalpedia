-- Prove2me | Theorems.hex_7e.hex_85.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_smooth_secNorm_sq_f49d3dc22dc6
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_smooth_secNorm_sq_f49d3dc22dc6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:13.118134+00:00
-- url     : https://prove2.me/theorems/7e856c64-1347-4df5-b568-419331ca7dd9
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit smooth sec Norm sq f49d3dc22dc6: P2 M Ground Theory Heights  Heights Analytic Limit smooth sec Norm sq f49d3dc22dc6
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit smooth sec Norm sq f49d3dc22dc6 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit smooth sec Norm sq f49d3dc22dc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L22-L38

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_smooth_secNorm_sq_f49d3dc22dc6 (hL : IsPotential A L) (hs : IsSection A L s) :
    A.Smooth fun x => secNorm L s x ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«smooth_secNorm_sq» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_smooth_secNorm_sq_f49d3dc22dc6
