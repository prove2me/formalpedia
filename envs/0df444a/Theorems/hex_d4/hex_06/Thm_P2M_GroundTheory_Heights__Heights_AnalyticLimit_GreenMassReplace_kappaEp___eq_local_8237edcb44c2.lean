-- Prove2me | Theorems.hex_d4.hex_06.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_kappaEp___eq_local_8237edcb44c2
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_kappaEp___eq_local_8237edcb44c2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:44.00913+00:00
-- url     : https://prove2.me/theorems/d406b584-768f-5d20-a7fe-a5ebe4e0b1f6
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace kappa Ep   eq local 8237edcb44c2: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace kappa Ep   eq local 8237ed
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace kappa Ep   eq local 8237edcb44c2 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Replace kappa Ep   eq local 8237edcb44c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassReplaceKappa.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassReplaceKappa.lean#L49-L56

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_f3.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PKaehlerBound
import Definitions.hex_2d.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplaceLevi
import Definitions.hex_92.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassReplaceKappa
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr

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
open Filter Topology MeasureTheory
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsSNC logNormSec)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassReplace
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_kappaEp___eq_local_8237edcb44c2 {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ}
    (hS : IsSection A L s) {x y : X} (hy : y ∈ L.U x) {ε : ℝ} (hε : 0 < ε) :
    (kappaEp L s ε).φ x y = Real.log (‖s x y‖ ^ 2 + ε * Real.exp (2 * L.φ x y)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassReplace».«kappaEp_φ_eq_local» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_kappaEp___eq_local_8237edcb44c2
